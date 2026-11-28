// Size-ordered independent partial-3-tree enumeration with concrete adjacency
// graphs. Compilation and replay take place in
// workers/counterexample/r5_transfer_results.
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sys/resource.h>
#include <unordered_set>
#include <vector>
using namespace std;
using Word = uint64_t;
using Triple = array<int, 3>;
constexpr Triple outer = {0, 1, 2};
constexpr array<Triple, 3> faces = {Triple{1, 2, 3}, Triple{0, 2, 3},
                                    Triple{0, 1, 3}};
struct Graph {
  int n = 0;
  array<Word, 35> a{};
  void edge(int u, int v) {
    assert(u != v && !(a[u] >> v & 1));
    a[u] |= 1ull << v;
    a[v] |= 1ull << u;
  }
  void attach(const Graph &g, Triple t) {
    int offset = n - 3;
    n += g.n - 3;
    assert(n <= 35);
    auto id = [&](int v) { return v < 3 ? t[v] : offset + v; };
    for (int u = 0; u < g.n; u++)
      for (Word b = g.a[u] & (~Word(0) << (u + 1)); b; b &= b - 1)
        edge(id(u), id(countr_zero(b)));
  }
  bool cyclic(int start, int u, Word seen, int depth) const {
    if ((depth == 3 || depth == 7) && (a[u] >> start & 1))
      return true;
    if (depth == 7)
      return false;
    for (Word b = a[u] & ~seen & (~Word(0) << (start + 1)); b; b &= b - 1) {
      int v = countr_zero(b);
      if (cyclic(start, v, seen | 1ull << v, depth + 1))
        return true;
    }
    return false;
  }
  bool forbidden(int low) const {
    for (int s = 0; s < low; s++)
      if (cyclic(s, s, 1ull << s, 0))
        return true;
    return false;
  }
};
struct Signature {
  array<int, 3> deg{};
  array<array<uint8_t, 2>, 3> lens{};
  explicit Signature(const Graph &g) {
    for (int s = 0; s < 3; s++) {
      deg[s] = min(3, popcount(g.a[s]));
      auto walk = [&](auto &&self, int u, Word seen, int l) -> void {
        if (u < 3 && u > s) {
          int missing = 3 - u - s;
          lens[missing][(seen >> missing) & 1] |= 1u << l;
        }
        if (l == 7)
          return;
        for (Word b = g.a[u] & ~seen; b; b &= b - 1) {
          int v = countr_zero(b);
          self(self, v, seen | 1ull << v, l + 1);
        }
      };
      walk(walk, s, 1ull << s, 0);
    }
  }
  Word key(Triple p) const {
    Word k = 0;
    for (int i : p)
      k = 4 * k + deg[i];
    for (int i : p)
      for (int j = 0; j < 2; j++)
        k = 64 * k + (lens[i][j] >> 2);
    return k;
  }
};
struct Piece {
  Graph g;
  vector<Triple> to;
}; // maps from old labels to new labels
struct Minimum {
  vector<vector<Piece>> levels;
  unordered_set<Word> seen;
  long long literal = 0, passed = 0, closed = 0;
  bool success = false;
  explicit Minimum(int n) : levels(n + 1) {}
  void accept(int n, const Graph &g) {
    passed++;
    Signature sig(g);
    Triple p = outer;
    Word minKey = ~Word(0);
    array<Word, 6> keys;
    int distinct = 0;
    vector<Triple> choices;
    do {
      Word key = sig.key(p);
      minKey = min(minKey, key);
      if (find(keys.begin(), keys.begin() + distinct, key) ==
          keys.begin() + distinct) {
        keys[distinct++] = key;
        Triple inverse;
        for (int i = 0; i < 3; i++)
          inverse[p[i]] = i;
        choices.push_back(inverse);
      }
    } while (next_permutation(p.begin(), p.end()));
    if (!seen.insert(minKey).second)
      return;
    levels[n].push_back({g, choices});
    for (int es = 0; es < 8; es++) {
      Graph fin = g;
      for (int j = 0; j < 3; j++)
        if (es >> j & 1)
          fin.edge((j + 1) % 3, (j + 2) % 3);
      if (popcount(fin.a[0]) < 3 || popcount(fin.a[1]) < 3 ||
          popcount(fin.a[2]) < 3)
        continue;
      closed++;
      if (!fin.forbidden(3)) {
        success = true;
        ofstream f("minimum_literal.edges");
        int edges = 0;
        for (int u = 0; u < fin.n; u++)
          edges += popcount(fin.a[u]);
        f << fin.n << ' ' << edges / 2 << '\n';
        for (int u = 0; u < fin.n; u++)
          for (int v = u + 1; v < fin.n; v++)
            if (fin.a[u] >> v & 1)
              f << u << ' ' << v << '\n';
        return;
      }
    }
  }
  void produce(int n, bool step, int count, Triple sizes) {
    Graph start;
    start.n = 3 + step;
    auto extend = [&](auto &&self, int j, const Graph &partial) -> void {
      if (success)
        return;
      if (j < count) {
        for (const auto &part : levels[sizes[j]])
          for (auto p : part.to) {
            Triple placement;
            for (int i = 0; i < 3; i++)
              placement[i] = step ? faces[j][p[i]] : p[i];
            Graph g = partial;
            g.attach(part.g, placement);
            self(self, j + 1, g);
            if (success)
              return;
          }
        return;
      }
      for (int es = 0; es < (step ? 8 : 1); es++) {
        literal++;
        Graph g = partial;
        if (step) {
          for (int i = 0; i < 3; i++)
            if (es >> i & 1)
              g.edge(i, 3);
          if (popcount(g.a[3]) < 3)
            continue;
        }
        if (g.forbidden(3 + step))
          continue;
        accept(n, g);
        if (success)
          return;
      }
    };
    extend(extend, 0, start);
  }
  void run(int limit) {
    cout << "interior\tminimal_new_profiles\tcumulative_candidates\tcumulative_"
            "passed\troot_tests\n";
    for (int n = 1; n <= limit && !success; n++) {
      if (n == 1)
        produce(n, true, 0, {});
      else
        produce(n, true, 1, {n - 1});
      for (int a = 1; 2 * a <= n - 1 && !success; a++)
        produce(n, true, 2, {a, n - 1 - a});
      for (int a = 1; 3 * a <= n - 1 && !success; a++)
        for (int b = a; a + 2 * b <= n - 1 && !success; b++)
          produce(n, true, 3, {a, b, n - 1 - a - b});
      for (int a = 1; 2 * a <= n && !success; a++)
        produce(n, false, 2, {a, n - a});
      cout << n << '\t' << levels[n].size() << '\t' << literal << '\t' << passed
           << '\t' << closed << endl;
    }
  }
};
int main(int argc, char **argv) {
  int maxInterior = argc > 1 ? stoi(argv[1]) : 31;
  if (maxInterior < 1 || maxInterior > 31)
    return 2;
  Minimum search(maxInterior);
  search.run(maxInterior);
  rusage r;
  getrusage(RUSAGE_SELF, &r);
  cerr << "completed_minimum_search " << search.success << " cpu_s "
       << (double)clock() / CLOCKS_PER_SEC << " peak_rss_bytes " << r.ru_maxrss
       << " heap_peak " << direct_heap::peak << '\n';
}
