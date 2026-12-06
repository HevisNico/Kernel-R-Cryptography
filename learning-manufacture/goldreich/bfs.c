// Exact BFS over (gains, per-pair count<=2, per-pair first lesson) for the guarded-cell model, cap 1.
// Input (stdin): NCELLS NPAIRS NLESSONS RESTRICTED
//   per cell: theta k  then k pairs (type idx) type 0=line 1=cell
//   per lesson: kind pair nlines lines...   kind 0=A 1=B 2=E
//   NOUT then per output: port index of z0 and z1 (z1 = z0+1)
// Output: per final: readout bits, then 2^NPAIRS bitmask of x (hex words) that reach it; '?' flag if some history has an unlived pair.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int NC, NPAIR, NL, RESTR, NP, NB, REC;
int *th, *pk, *poff, *ptype, *pidx, *lkind, *lpair; uint32_t *lmask;
int NOUT, *outp;
uint8_t *store; size_t nstore = 0, capstore;
uint32_t *ht; size_t htsz;
static inline int getb(const uint8_t *g, int p) { return (g[p >> 3] >> (p & 7)) & 1; }
static inline void setb(uint8_t *g, int p) { g[p >> 3] |= 1 << (p & 7); }
uint64_t hsh(const uint8_t *r) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < REC; i++) { h ^= r[i]; h *= 1099511628211ULL; } return h; }
long find_or_add(const uint8_t *r, int *added) {
  uint64_t h = hsh(r) & (htsz - 1);
  while (ht[h]) { uint8_t *s = store + (size_t)(ht[h] - 1) * REC; if (!memcmp(s, r, REC)) { *added = 0; return ht[h] - 1; } h = (h + 1) & (htsz - 1); }
  if (nstore >= capstore) { fprintf(stderr, "store full\n"); exit(2); }
  memcpy(store + nstore * REC, r, REC); ht[h] = ++nstore; *added = 1; return nstore - 1;
}
int fired[100000];
int step(const uint8_t *g, uint8_t *out, int L) {
  memcpy(out, g, NB); int wrote = 0;
  for (int c = 0; c < NC; c++) {
    int s = 0, np = 0;
    for (int k = 0; k < pk[c]; k++) { int p = poff[c] + k; int a = ptype[p] == 0 ? (lmask[L] >> pidx[p]) & 1 : fired[pidx[p]]; if (a) { np++; s += getb(g, p); } }
    if (!np) { fired[c] = 0; continue; }
    if (s >= th[c]) { fired[c] = 1; continue; }
    fired[c] = 0;
    for (int k = 0; k < pk[c]; k++) { int p = poff[c] + k; int a = ptype[p] == 0 ? (lmask[L] >> pidx[p]) & 1 : fired[pidx[p]]; if (a && !getb(g, p)) { setb(out, p); wrote = 1; } }
  }
  return wrote;
}
int main(int argc, char **argv) {
  capstore = argc > 1 ? atol(argv[1]) : 20000000;
  if (scanf("%d %d %d %d", &NC, &NPAIR, &NL, &RESTR) != 4) return 1;
  th = malloc(NC * sizeof(int)); pk = malloc(NC * sizeof(int)); poff = malloc(NC * sizeof(int));
  ptype = malloc(2000000 * sizeof(int)); pidx = malloc(2000000 * sizeof(int)); NP = 0;
  for (int c = 0; c < NC; c++) { scanf("%d %d", &th[c], &pk[c]); poff[c] = NP; for (int k = 0; k < pk[c]; k++) { scanf("%d %d", &ptype[NP], &pidx[NP]); NP++; } }
  lkind = malloc(NL * sizeof(int)); lpair = malloc(NL * sizeof(int)); lmask = malloc(NL * sizeof(uint32_t));
  for (int l = 0; l < NL; l++) { int m; scanf("%d %d %d", &lkind[l], &lpair[l], &m); lmask[l] = 0; for (int k = 0; k < m; k++) { int x; scanf("%d", &x); lmask[l] |= 1u << x; } }
  scanf("%d", &NOUT); outp = malloc(NOUT * sizeof(int)); for (int j = 0; j < NOUT; j++) scanf("%d", &outp[j]);
  NB = (NP + 7) / 8; REC = NB + 2 * NPAIR + 1; int NSW = 0; for (int l = 0; l < NL; l++) if (lkind[l] == 3) NSW++;
  store = malloc(capstore * REC); htsz = 1; while (htsz < 2 * capstore) htsz <<= 1; ht = calloc(htsz, sizeof(uint32_t));
  uint8_t *r = calloc(REC, 1), *r2 = malloc(REC);
  for (int i = 0; i < NPAIR; i++) r[NB + NPAIR + i] = 2;  // first = none
  int added; find_or_add(r, &added);
  // finals: keyed by gains; store in a simple list (few)
  int NX = 1 << NPAIR, W = (NX + 63) / 64;
  int maxf = 100000, nf = 0; uint8_t *fg = malloc((size_t)maxf * NB); uint64_t *fx = calloc((size_t)maxf * W, 8); int *fq = calloc(maxf, sizeof(int));
  size_t head = 0; long nfinalnodes = 0;
  while (head < nstore) {
    memcpy(r, store + head * REC, REC); head++;
    int allc2 = 1; for (int i = 0; i < NPAIR; i++) if (r[NB + i] < 2) allc2 = 0;
    int frozen = 1;
    for (int l = 0; l < NL; l++) {
      int ec = r[NB + 2 * NPAIR];
      if (lkind[l] == 2 && RESTR && !allc2) continue;
      if (lkind[l] == 3 && RESTR && ec < 2) continue;
      int w = step(r, r2, l); if (w) frozen = 0;
      memcpy(r2 + NB, r + NB, 2 * NPAIR + 1);
      if (lkind[l] == 2 && r2[NB + 2 * NPAIR] < 2) r2[NB + 2 * NPAIR]++;
      if (lkind[l] < 2) { int i = lpair[l]; if (r2[NB + i] < 2) r2[NB + i]++; if (r2[NB + NPAIR + i] == 2) r2[NB + NPAIR + i] = lkind[l] == 0 ? 1 : 0; }
      find_or_add(r2, &added);
    }
    if (frozen && ((allc2 && (NSW == 0 || r[NB + 2 * NPAIR] >= 2)) || !RESTR)) {
      nfinalnodes++;
      int f; for (f = 0; f < nf; f++) if (!memcmp(fg + (size_t)f * NB, r, NB)) break;
      if (f == nf) { if (nf >= maxf) { fprintf(stderr, "too many finals\n"); exit(3); } memcpy(fg + (size_t)f * NB, r, NB); nf++; }
      int x = 0, q = 0; for (int i = 0; i < NPAIR; i++) { int v = r[NB + NPAIR + i]; if (v == 2) q = 1; else if (v) x |= 1 << i; }
      if (q) fq[f] = 1; else fx[(size_t)f * W + x / 64] |= 1ULL << (x % 64);
    }
  }
  printf("NODES %zu FINALNODES %ld FINALS %d\n", nstore, nfinalnodes, nf);
  for (int f = 0; f < nf; f++) {
    printf("F ");
    for (int j = 0; j < NOUT; j++) printf("%d%d ", getb(fg + (size_t)f * NB, outp[j]), getb(fg + (size_t)f * NB, outp[j] + 1));
    printf("%d ", fq[f]);
    int ones = 0; for (int p = 0; p < NP; p++) ones += getb(fg + (size_t)f * NB, p);
    printf("%d ", ones);
    for (int w = 0; w < W; w++) printf("%016llx", (unsigned long long)fx[(size_t)f * W + w]);
    printf("\n");
  }
  return 0;
}
