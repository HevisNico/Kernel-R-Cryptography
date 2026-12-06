// Exhaustive BFS for front-end F + gadget, cap 1, presets allowed.
// stdin: NC NLINES NPAIR ALLMASKS
//  per cell: theta k then k triples (type idx preset) type 0=external line 1=cell
//  lines: 0..n-1 = L_A_i, n..2n-1 = L_B_i, 2n = L_E
// Lessons: ALLMASKS=1 -> every nonempty subset of the lines; 0 -> singletons only.
// Node = (gain bits, first[i] in {0=B,1=A,2=none}). first set by the first SINGLE-line pair lesson.
// Also counts (node, multi-line lesson) pairs that write anything ("garble leaks").
// Output: NODES, FINALS, LEAKS; then per final: gain bits hex, qflag, x-bitmask hex.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int NC, NLINES, NPAIR, ALL, NP, NB, REC;
int *th, *pk, *poff, *ptype, *pidx, *ppre;
uint8_t *store; size_t nstore = 0, capstore; uint32_t *ht; size_t htsz;
static inline int getb(const uint8_t *g, int p) { return (g[p >> 3] >> (p & 7)) & 1; }
static inline void setb(uint8_t *g, int p) { g[p >> 3] |= 1 << (p & 7); }
uint64_t hsh(const uint8_t *r) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < REC; i++) { h ^= r[i]; h *= 1099511628211ULL; } return h; }
long find_or_add(const uint8_t *r, int *added) {
  uint64_t h = hsh(r) & (htsz - 1);
  while (ht[h]) { uint8_t *s = store + (size_t)(ht[h] - 1) * REC; if (!memcmp(s, r, REC)) { *added = 0; return ht[h] - 1; } h = (h + 1) & (htsz - 1); }
  if (nstore >= capstore) { fprintf(stderr, "store full\n"); exit(2); }
  memcpy(store + nstore * REC, r, REC); ht[h] = ++nstore; *added = 1; return nstore - 1;
}
int fired[200000];
int step(const uint8_t *g, uint8_t *out, uint32_t L) {
  memcpy(out, g, NB); int wrote = 0;
  for (int c = 0; c < NC; c++) {
    int s = 0, np = 0;
    for (int k = 0; k < pk[c]; k++) { int p = poff[c] + k; int a = ptype[p] == 0 ? (L >> pidx[p]) & 1 : fired[pidx[p]]; if (a) { np++; s += getb(g, p); } }
    if (!np) { fired[c] = 0; continue; }
    if (s >= th[c]) { fired[c] = 1; continue; }
    fired[c] = 0;
    for (int k = 0; k < pk[c]; k++) { int p = poff[c] + k; int a = ptype[p] == 0 ? (L >> pidx[p]) & 1 : fired[pidx[p]]; if (a && !getb(g, p)) { setb(out, p); wrote = 1; } }
  }
  return wrote;
}
int main(int argc, char **argv) {
  capstore = argc > 1 ? atol(argv[1]) : 20000000;
  if (scanf("%d %d %d %d", &NC, &NLINES, &NPAIR, &ALL) != 4) return 1;
  th = malloc(NC * sizeof(int)); pk = malloc(NC * sizeof(int)); poff = malloc(NC * sizeof(int));
  ptype = malloc(4000000 * sizeof(int)); pidx = malloc(4000000 * sizeof(int)); ppre = malloc(4000000 * sizeof(int)); NP = 0;
  for (int c = 0; c < NC; c++) { if (scanf("%d %d", &th[c], &pk[c]) != 2) return 1; poff[c] = NP;
    for (int k = 0; k < pk[c]; k++) { if (scanf("%d %d %d", &ptype[NP], &pidx[NP], &ppre[NP]) != 3) return 1; NP++; } }
  NB = (NP + 7) / 8; REC = NB + NPAIR;
  store = malloc(capstore * REC); htsz = 1; while (htsz < 2 * capstore) htsz <<= 1; ht = calloc(htsz, sizeof(uint32_t));
  uint8_t *r = calloc(REC, 1), *r2 = malloc(REC);
  for (int p = 0; p < NP; p++) if (ppre[p]) setb(r, p);
  for (int i = 0; i < NPAIR; i++) r[NB + i] = 2;
  int added; find_or_add(r, &added);
  int nmask = 0; uint32_t *masks = malloc(sizeof(uint32_t) << NLINES);
  if (ALL) for (uint32_t m = 1; m < (1u << NLINES); m++) masks[nmask++] = m; else for (int l = 0; l < NLINES; l++) masks[nmask++] = 1u << l;
  int NX = 1 << NPAIR, W = (NX + 63) / 64;
  int maxf = 200000, nf = 0; uint8_t *fg = malloc((size_t)maxf * NB); uint64_t *fx = calloc((size_t)maxf * W, 8); int *fq = calloc(maxf, sizeof(int));
  size_t head = 0; long leaks = 0, nfinalnodes = 0, presetwrites = 0;
  while (head < nstore) {
    memcpy(r, store + head * REC, REC); head++;
    int frozen = 1;
    for (int li = 0; li < nmask; li++) {
      uint32_t L = masks[li];
      int w = step(r, r2, L);
      memcpy(r2 + NB, r + NB, NPAIR);
      if (!w) continue;  // no write -> same node (first only set by lived lessons)
      frozen = 0;
      if (__builtin_popcount(L) >= 2) leaks++;
      if (__builtin_popcount(L) == 1) { int l = __builtin_ctz(L); if (l < 2 * NPAIR) { int i = l % NPAIR; if (r2[NB + i] == 2) r2[NB + i] = l < NPAIR ? 1 : 0; } }
      find_or_add(r2, &added);
    }
    if (frozen) {
      nfinalnodes++;
      int f; for (f = 0; f < nf; f++) if (!memcmp(fg + (size_t)f * NB, r, NB)) break;
      if (f == nf) { if (nf >= maxf) { fprintf(stderr, "too many finals\n"); exit(3); } memcpy(fg + (size_t)f * NB, r, NB); nf++; }
      int x = 0, q = 0; for (int i = 0; i < NPAIR; i++) { int v = r[NB + i]; if (v == 2) q = 1; else if (v) x |= 1 << i; }
      if (q) fq[f] = 1; else fx[(size_t)f * W + x / 64] |= 1ULL << (x % 64);
    }
  }
  printf("NODES %zu FINALNODES %ld FINALS %d LEAKS %ld\n", nstore, nfinalnodes, nf, leaks);
  for (int f = 0; f < nf; f++) {
    printf("F ");
    for (int b = 0; b < NB; b++) printf("%02x", fg[(size_t)f * NB + b]);
    printf(" %d ", fq[f]);
    for (int w = 0; w < W; w++) printf("%016llx", (unsigned long long)fx[(size_t)f * W + w]);
    printf("\n");
  }
  return 0;
}
