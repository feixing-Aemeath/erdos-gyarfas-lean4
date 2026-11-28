#define R4_HEAP_MIB 196
#include <cstdint>
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <sys/resource.h>
#include <unordered_set>
#include <vector>
using namespace std;
using Word = uint64_t;
constexpr int maxn = 39;
using Packed = array<Word, 12>;
struct H {
  int n = 0;
  array<Word, maxn> a{};
};
using Colors = array<int, maxn>;
struct Hash {
  size_t operator()(const Packed &k) const {
    Word r = 0x243f6a8885a308d3ULL;
    for (Word v : k)
      r = (r ^ (v + 0x9e3779b97f4a7c15ULL + (r << 6) + (r >> 2))) *
          0x94d049bb133111ebULL;
    return r;
  }
};
Word bt(int i) { return 1ull << i; }
H decode(const Packed &code, int n) {
  H g;
  g.n = n;
  int k = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++, k++)
      if (code[k >> 6] >> (k & 63) & 1) {
        g.a[i] |= bt(j);
        g.a[j] |= bt(i);
      }
  return g;
}
Packed encode(const H &g, const Colors &order) {
  Packed p{};
  for (int i = 0, k = 0; i < g.n; i++)
    for (int j = 0; j < i; j++, k++)
      if (g.a[order[i]] & bt(order[j]))
        p[k >> 6] |= bt(k & 63);
  return p;
}
Packed canon(const H &g, Colors col) {
  array<pair<Word, int>, maxn> r{};
  array<Word, maxn> sum{};
  array<int, maxn> sizes{};
  int colors = 1 + *max_element(col.begin(), col.begin() + g.n);
  for (;;) {
    for (int j = 0; j < colors; j++) {
      Word x = j + 0x9e3779b97f4a7c15ULL;
      x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
      x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
      sum[j] = x ^ (x >> 31);
    }
    for (int u = 0; u < g.n; u++) {
      Word s = 0;
      for (Word b = g.a[u]; b; b &= b - 1)
        s += sum[col[countr_zero(b)]];
      r[u] = {s, u};
    }
    sort(r.begin(), r.begin() + g.n, [&](const auto &a, const auto &b) {
      return pair(col[a.second], a.first) < pair(col[b.second], b.first);
    });
    Colors next{};
    int nc = 0;
    sizes.fill(0);
    for (int i = 0; i < g.n; i++) {
      if (i && (r[i].first != r[i - 1].first ||
                col[r[i].second] != col[r[i - 1].second]))
        nc++;
      next[r[i].second] = nc;
      sizes[nc]++;
    }
    col = next;
    nc++;
    if (nc == colors)
      break;
    colors = nc;
  }
  if (colors == g.n) {
    Colors order;
    for (int u = 0; u < g.n; u++)
      order[col[u]] = u;
    return encode(g, order);
  }
  int cell = -1;
  for (int i = 0; i < colors; i++)
    if (sizes[i] > 1 && (cell < 0 || sizes[i] < sizes[cell]))
      cell = i;
  Packed best;
  best.fill(~0ull);
  for (int u = 0; u < g.n; u++)
    if (col[u] == cell) {
      // Adjacent or nonadjacent twins generate identical canonical refinements.
      bool twin = false;
      for (int v = 0; v < u; v++)
        if (col[v] == cell && !((g.a[u] ^ g.a[v]) & ~(bt(u) | bt(v)))) {
          twin = true;
          break;
        }
      if (twin)
        continue;
      auto child = col;
      for (int i = 0; i < g.n; i++)
        if (col[i] > cell || col[i] == cell && i != u)
          child[i]++;
      best = min(best, canon(g, child));
    }
  return best;
}
bool path(const H &g, int u, int v, int l, Word seen) {
  if (l == 1)
    return g.a[u] & bt(v);
  for (Word b = g.a[u] & ~(seen | bt(v)); b; b &= b - 1) {
    int w = countr_zero(b);
    if (path(g, w, v, l - 1, seen | bt(w)))
      return true;
  }
  return false;
}
int main(int argc, char **argv) {
  int L = argc > 1 ? stoi(argv[1]) : 16,
      cap = argc > 2 ? stoi(argv[2]) : 180000;
  string stem = "r6_peel_packed" + to_string(L);
  ofstream eligible(stem + "_eligible.txt");
  vector<Packed> layer(1);
  long tested = 0;
  bool limited = false, win = false;
  cout << "n\tclasses\tvalid_markings\textensions\tnext\n";
  for (int n = 0; n < maxn - 1 && !layer.empty() && !limited && !win; n++) {
    unordered_set<Packed, Hash> next;
    next.reserve(min(cap, 3 * (int)layer.size() + 100));
    long marked = 0, ext = 0;
    for (const Packed &p : layer) {
      H g = decode(p, n);
      Word low = 0, two = 0;
      for (int u = 0; u < n; u++) {
        int d = popcount(g.a[u]);
        if (d <= 2)
          low |= bt(u);
        if (d == 2)
          two |= bt(u);
      }
      array<Word, maxn> computed{}, blocked{};
      auto rejects = [&](int u, int v) {
        if (computed[u] & bt(v))
          return bool(blocked[u] & bt(v));
        computed[u] |= bt(v);
        computed[v] |= bt(u);
        bool bad = g.a[u] & g.a[v];
        for (int l = 8; l <= L && !bad; l *= 2)
          if (l - 2 < n)
            bad = path(g, u, v, l - 2, bt(u));
        if (bad) {
          blocked[u] |= bt(v);
          blocked[v] |= bt(u);
        }
        return bad;
      };
      if (low == two && popcount(low) <= 3)
        for (int a = 0; a < n; a++)
          for (int b = 0; b < a; b++)
            for (int c = 0; c < b; c++)
              if (!(low & ~(bt(a) | bt(b) | bt(c)))) {
                marked++;
                if (L >= 16) {
                  eligible << n << ' ' << a << ' ' << b << ' ' << c;
                  for (int i = 0; i < n; i++)
                    eligible << ' ' << g.a[i];
                  eligible << '\n';
                }
                if (!rejects(a, b) && !rejects(a, c) && !rejects(b, c)) {
                  win = true;
                  ofstream f(stem + ".edges");
                  int edges = 3;
                  for (int i = 0; i < n; i++)
                    edges += popcount(g.a[i] & (bt(i) - 1));
                  f << n + 1 << ' ' << edges << '\n';
                  for (int i = 0; i < n; i++)
                    for (int j = 0; j < i; j++)
                      if (g.a[i] & bt(j))
                        f << i << ' ' << j << '\n';
                  for (int z : {a, b, c})
                    f << n << ' ' << z << '\n';
                }
              }
      if (win)
        break;
      auto emit = [&](Word to) {
        if (1 + popcount(low & ~(to & two)) > 5)
          return;
        if (popcount(to) == 2 &&
            rejects(countr_zero(to), countr_zero(to & (to - 1))))
          return;
        ext++;
        g.n++;
        g.a[n] = to;
        for (Word b = to; b; b &= b - 1)
          g.a[countr_zero(b)] |= bt(n);
        auto key = canon(g, {});
        next.insert(key);
        for (Word b = to; b; b &= b - 1)
          g.a[countr_zero(b)] ^= bt(n);
        g.n--;
      };
      emit(0);
      for (int i = 0; i < n; i++) {
        emit(bt(i));
        for (int j = 0; j < i; j++)
          emit(bt(i) | bt(j));
      }
      if ((int)next.size() >= cap) {
        limited = true;
        break;
      }
    }
    cout << n << '\t' << layer.size() << '\t' << marked << '\t' << ext << '\t'
         << next.size() << endl;
    tested += marked;
    if (!limited && !win)
      layer.assign(next.begin(), next.end());
  }
  rusage r;
  getrusage(RUSAGE_SELF, &r);
  cerr << "result "
       << (win             ? "witness"
           : limited       ? "cap"
           : layer.empty() ? "closed"
                           : "order_cap")
       << " examined_markings " << tested << " cpu_s "
       << double(clock()) / CLOCKS_PER_SEC << " peak_rss_bytes " << r.ru_maxrss
       << " heap_peak " << direct_heap::peak << '\n';
}
