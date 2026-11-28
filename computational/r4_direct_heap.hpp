#pragma once
#include <cstddef>
#include <cstdlib>
#include <limits>
#include <new>
// Single-threaded search-only C++ allocator. All search tables, adjacency
// lists, buffers and other C++ dynamic objects share this cap. All program
// types have alignment at most alignof(std::max_align_t). Stack depth is
// bounded by 82.
namespace direct_heap {
struct alignas(std::max_align_t) Header {
  std::size_t bytes;
};
inline std::size_t live = 0, peak = 0;
#ifndef R4_HEAP_MIB
#define R4_HEAP_MIB 48
#endif
static_assert(R4_HEAP_MIB > 0 && R4_HEAP_MIB <= 224);
inline constexpr std::size_t cap = std::size_t(R4_HEAP_MIB) << 20;
inline void *allocate(std::size_t n) {
  if (cap - live < sizeof(Header) || n > cap - live - sizeof(Header))
    throw std::bad_alloc();
  std::size_t size = n + sizeof(Header);
  auto *h = static_cast<Header *>(std::malloc(size));
  if (!h)
    throw std::bad_alloc();
  h->bytes = size;
  live += size;
  if (live > peak)
    peak = live;
  return h + 1;
}
inline void release(void *p) {
  if (!p)
    return;
  auto *h = static_cast<Header *>(p) - 1;
  live -= h->bytes;
  std::free(h);
}
} // namespace direct_heap
void *operator new(std::size_t n) { return direct_heap::allocate(n); }
void *operator new[](std::size_t n) { return direct_heap::allocate(n); }
void operator delete(void *p) noexcept { direct_heap::release(p); }
void operator delete[](void *p) noexcept { direct_heap::release(p); }
void operator delete(void *p, std::size_t) noexcept { direct_heap::release(p); }
void operator delete[](void *p, std::size_t) noexcept {
  direct_heap::release(p);
}
