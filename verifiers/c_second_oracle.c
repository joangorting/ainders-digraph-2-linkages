/* Theorem C, second program: fast search for violated conditions.
 *
 * violated() receives a tentative solution of the finite structure and returns clauses that it violates:
 *   (ii)  cuts:  for a deleted set X of at most 2 non-contracted vertices, and an ordered pair (s,t),
 *                all virtual arcs from the side S (containing s) to the side T (containing t);
 *   (iii) links: a real path between the ends of one pair and a disjoint sequence of virtual arcs between the
 *                ends of the other pair.
 * Output format: length, literals, length, literals, ...  Only c_second_find.py uses this file.  Its answers are
 * not trusted: c_second_check.py tests every clause again, without this file.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u;
#define FOR(b, m) for (u _m = (m), b; _m && (b = __builtin_ctzll(_m), 1); _m &= _m - 1)
#define RV(p, q) (1 + 2 * ((p) * n + (q)))   /* real arc p -> q    */
#define VV(p, q) (2 + 2 * ((p) * n + (q)))   /* virtual arc p => q */

static int n, pos, cap, ncl, cnt, maxper, deeper, P[64], *O;
static u ro[64], vo[64], vi[64];

static u reach(u *o, int s, u al) {
    u seen = 1ull << s, fr = seen;
    while (fr) {
        u nx = 0;
        FOR(p, fr) nx |= o[p];
        fr = nx & al & ~seen;
        seen |= fr;
    }
    return seen;
}

static int bfs(u *o, int s, int t, u al, int *path) {
    int par[64], q[64], h = 0, e = 0;
    u seen = 1ull << s;
    q[e++] = s;
    par[s] = -1;
    al |= 1ull << t;
    while (h < e) {
        int p = q[h++];
        u c = o[p] & al & ~seen;
        FOR(x, c) {
            seen |= 1ull << x;
            par[x] = p;
            if ((int)x == t) {
                int L = 0, tmp[64];
                for (int y = t; y >= 0; y = par[y]) tmp[L++] = y;
                for (int i = 0; i < L; i++) path[i] = tmp[L - 1 - i];
                return L;
            }
            q[e++] = x;
        }
    }
    return 0;
}

static void emit(int *R, int L, int *Q, int M) {
    if (pos + L + M + 4 > cap) return;
    int h = pos++;
    for (int i = 0; i + 1 < L; i++) O[pos++] = -RV(R[i], R[i + 1]);
    for (int i = 0; i + 1 < M; i++) O[pos++] = -VV(Q[i], Q[i + 1]);
    O[h] = pos - h - 1;
    ncl++;
}

static void dfs(int len, int depth, u fr, u ban, int t, int a, int b) {
    if (cnt >= maxper) return;
    int p = P[len - 1];
    if (ro[p] >> t & 1) {
        if (len == depth) {
            int Q[64], M;
            P[len] = t;
            if ((M = bfs(vo, a, b, fr, Q))) { emit(P, len + 1, Q, M); cnt++; }
            if ((M = bfs(vo, b, a, fr, Q))) { emit(P, len + 1, Q, M); cnt++; }
        }
        return;
    }
    if (len >= depth) { deeper = 1; return; }
    u c = ro[p] & fr & ~ban;
    FOR(x, c) {
        u f2 = fr & ~(1ull << x);
        if ((reach(vo, a, f2 | 1ull << b) >> b & 1) || (reach(vo, b, f2 | 1ull << a) >> a & 1)) {
            P[len] = x;
            dfs(len + 1, depth, f2, ban | c, t, a, b);
        }
    }
}

typedef struct { int w; u S, T; } cut;
static int smaller(const void *a, const void *b) {
    const cut *x = a, *y = b;
    if (x->w != y->w) return x->w < y->w ? -1 : 1;
    if (x->S != y->S) return x->S < y->S ? -1 : 1;
    return x->T < y->T ? -1 : x->T > y->T;
}

int violated(int n_, const int *m, u contracted, int max_cuts, int max_links, int *out, int cap_) {
    static const int D[4][2] = {{0, 1}, {1, 0}, {2, 3}, {3, 2}};
    static cut C[20000];
    n = n_; O = out; cap = cap_; pos = 0; ncl = 0;
    memset(ro, 0, sizeof ro); memset(vo, 0, sizeof vo); memset(vi, 0, sizeof vi);
    for (int p = 0; p < n; p++) for (int q = 0; q < n; q++) if (p != q) {
        if (m[RV(p, q) - 1] > 0) ro[p] |= 1ull << q;
        if (m[VV(p, q) - 1] > 0) { vo[p] |= 1ull << q; vi[q] |= 1ull << p; }
    }
    u SP = ((1ull << n) - 1) & ~15ull;
    for (int d = 0; d < 4; d++) {
        int s = D[d][0], t = D[d][1], nc = 0, g = 0;
        u ps = 0, pt = 0;
        for (int x = 3; x < n; x++) {                       /* x = 3: no first deleted vertex */
            if (x > 3 && (contracted >> x & 1)) continue;
            for (int y = x; y < n; y++) {                   /* y = x: no second deleted vertex */
                if (y > x && ((contracted >> y & 1) || x == 3)) continue;
                u X = 0;
                if (x > 3) X |= 1ull << x;
                if (y > x) X |= 1ull << y;
                u al = (SP & ~X) | 1ull << s | 1ull << t, F = reach(vo, s, al), B;
                if (F >> t & 1) continue;
                B = reach(vi, t, al);
                C[nc++] = (cut){__builtin_popcountll(F) * __builtin_popcountll(al & ~F), F, al & ~F};
                C[nc++] = (cut){__builtin_popcountll(al & ~B) * __builtin_popcountll(B), al & ~B, B};
            }
        }
        qsort(C, nc, sizeof(cut), smaller);
        for (int i = 0; i < nc && g < max_cuts; i++) {
            if (C[i].S == ps && C[i].T == pt) continue;
            ps = C[i].S; pt = C[i].T;
            if (pos + C[i].w + 2 > cap) break;
            O[pos++] = C[i].w;
            FOR(p, C[i].S) FOR(q, C[i].T) O[pos++] = VV(p, q);
            ncl++; g++;
        }
    }
    maxper = max_links;
    for (int d = 0; d < 4; d++) {
        int s = D[d][0], t = D[d][1], a = d < 2 ? 2 : 0;
        cnt = 0;
        for (int depth = 2; depth < n; depth++) {
            deeper = 0;
            P[0] = s;
            dfs(1, depth, SP, 0, t, a, a + 1);
            if (cnt >= maxper || !deeper) break;
        }
    }
    return ncl;
}
