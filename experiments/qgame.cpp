// Exact adaptive list game for list sizes q=3..6 on all square-free words up to renaming.
// A_q(u,k): provider offers q letters after seeing u; minimum number of square-free
// continuations of length k. F_q(u,k): continuations inside one fixed q-letter alphabet.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using std::vector; using std::sort; using std::max;
typedef unsigned long long u64;
const int QN = 4; // q = 3,4,5,6
int n;
unsigned char w[40];
struct Val { u64 A[QN], F[QN]; };
// statistics
u64 nodes = 0, mism[QN] = {}, nviol[QN] = {}, rviol = 0;
// tiec[q][j]: exists full-alphabet u with A(u new, j) == max old child F(uz, j) and that max > 0... (also count)
u64 tiec[QN][40] = {}, strictc[QN][40] = {}, tiepos[QN][40] = {};
bool square_suffix(int len) { // does w[0..len) end with a square
  for (int q = 1; 2 * q <= len; q++) {
    bool eq = true;
    for (int i = 0; i < q && eq; i++) eq = w[len - 1 - i] == w[len - 1 - i - q];
    if (eq) return true;
  }
  return false;
}
Val go(int len, int m) { // w[0..len) square-free with m distinct letters; k = n - len
  nodes++;
  Val r;
  int k = n - len;
  if (k == 0) { for (int i = 0; i < QN; i++) { r.A[i] = 1; r.F[i] = (m <= i + 3); } return r; }
  Val child[41]; bool ok[41]; int cnt = 0;
  int last = len ? w[len - 1] : -1;
  for (int z = 0; z <= m; z++) {
    ok[z] = false;
    if (z == last) continue;
    w[len] = z;
    if (z < m && square_suffix(len + 1)) { for (int i = 0; i < QN; i++) child[z].A[i] = child[z].F[i] = 0; ok[z] = true; continue; }
    child[z] = go(len + 1, z == m ? m + 1 : m);
    ok[z] = true;
  }
  (void)cnt;
  for (int i = 0; i < QN; i++) {
    int q = i + 3;
    // A: q-1 smallest among old (z<m, z!=last) and new repeated
    vector<u64> v;
    for (int z = 0; z < m; z++) if (z != last) v.push_back(child[z].A[i]);
    sort(v.begin(), v.end());
    u64 nw = child[m].A[i];
    int slots = len ? q - 1 : q; // at the empty word there is no dead repeat
    u64 s = 0; size_t t = 0;
    for (int c = 0; c < slots; c++) { if (t < v.size() && v[t] <= nw) s += v[t++]; else s += nw; }
    r.A[i] = s;
    // F: fixed alphabet of q letters
    if (m <= q) {
      u64 f = 0;
      for (int z = 0; z < m; z++) if (z != last) f += child[z].F[i];
      if (m < q) f += (u64)(q - m) * child[m].F[i];
      r.F[i] = f;
      if (r.A[i] != r.F[i]) mism[i]++;
    } else r.F[i] = 0;
    // new-letter dominance for arbitrary histories
    for (int z = 0; z < m; z++) if (z != last && child[z].A[i] > nw) nviol[i]++;
    // ties at full alphabet
    if (m == q && len) {
      u64 mx = 0; for (int z = 0; z < m; z++) if (z != last) mx = max(mx, child[z].F[i]);
      int j = k - 1;
      if (nw == mx) { tiec[i][j]++; if (mx > 0) tiepos[i][j]++; } else if (nw > mx) strictc[i][j]++;
    }
  }
  return r;
}
int main(int argc, char **argv) {
  n = atoi(argv[1]);
  Val r = go(0, 0);
  printf("n %d nodes %llu\n", n, nodes);
  for (int i = 0; i < QN; i++) {
    printf("q %d A %llu F %llu mismatches %llu newletter-violations %llu\n", i + 3, r.A[i], r.F[i], mism[i], nviol[i]);
    printf("  j: ties(all)/ties(max>0)/strict:");
    for (int j = 0; j < n; j++) if (tiec[i][j] + strictc[i][j]) printf(" %d:%llu/%llu/%llu", j, tiec[i][j], tiepos[i][j], strictc[i][j]);
    printf("\n");
  }
}
