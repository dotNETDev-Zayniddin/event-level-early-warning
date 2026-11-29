#!/usr/bin/env python3
"""CONFERENCE-001: R004-K01 uchun oldindan belgilangan hisoblash (EXPERIMENT_PROTOCOL.md).

Faqat standart kutubxona. Ishga tushirish: python3 -I scripts/r004_numeric.py
Chiqish: RESULTS.json, FIGURES/bounds.svg (CONFERENCE-001 papkasida).
Bu real kiberhujum ma'lumoti ustidagi tajriba emas; nazariy natijaning tasviri va tekshiruvi.
"""
import itertools
import json
import math
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EPS = 1e-9


def lower(m):
    return max(1.0 / m, 1.0 / (1.0 + 2.0 * math.sqrt(m)))


def upper(m):
    return 2.0 / (1.0 + math.sqrt(m))


def short_long_ratio(m, d):
    """Qisqa/uzun modelda eng yaxshi xotirasiz qoida nisbati (q ga bog'liq emas)."""
    x = min(1.0, 1.0 / (1.0 + d * (m - 1)))
    return (1 - d) * x + d * (1 - (1 - x) ** m)


# ---------- umumiy chekli model ----------
def build(scen, cells, N, L, H):
    """scen: [(mu, T)], cells[t][w]: tarix yacheykasi. Y, eta ni qaytaradi."""
    n = len(scen)
    Y = [[1.0 if (scen[w][1] is not None and t + L < scen[w][1] <= t + H) else 0.0
          for w in range(n)] for t in range(N)]
    eta = [[0.0] * n for _ in range(N)]
    for t in range(N):
        for w in range(n):
            num = sum(scen[x][0] * Y[t][x] for x in range(n) if cells[t][x] == cells[t][w])
            den = sum(scen[x][0] for x in range(n) if cells[t][x] == cells[t][w])
            eta[t][w] = num / den if den > 0 else 0.0
    return Y, eta


def opt_value(scen, cells, N, Y, B):
    """Barcha deterministik sababiy siyosatlar + yuqori botiq qobiq (chekli aralashma)."""
    n = len(scen)
    keys = [sorted(set(cells[t])) for t in range(N)]
    slots = [(t, c) for t in range(N) for c in keys[t]]
    pts = []
    for bits in itertools.product((0, 1), repeat=len(slots)):
        act = {s: b for s, b in zip(slots, bits)}
        C = F = 0.0
        for w in range(n):
            mu = scen[w][0]
            cov = 0
            for t in range(N):
                if act[(t, cells[t][w])]:
                    if Y[t][w] > 0:
                        cov = 1
                    else:
                        F += mu
            C += mu * cov
        pts.append((F, C))
    pts = sorted(set((round(f, 12), round(c, 12)) for f, c in pts))
    hull = []  # yuqori qobiq (monotone chain)
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    best = max(c for f, c in pts if f <= B + EPS)
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        if x1 <= B <= x2 and x2 > x1:
            best = max(best, y1 + (y2 - y1) * (B - x1) / (x2 - x1))
    return best


def capped_rule(scen, N, Y, eta, h, B):
    """exists_cut konstruksiyasi: q(eta) = h[eta>c] + theta[eta=c], FA = B yoki to'yingan."""
    n = len(scen)
    cost = {}
    for t in range(N):
        for w in range(n):
            x = round(eta[t][w], 12)
            cost[x] = cost.get(x, 0.0) + h * scen[w][0] * (1 - Y[t][w])
    total = sum(cost.values())
    if B >= total - EPS:
        c, theta = 0.0, h
    else:
        levels = sorted(cost, reverse=True)
        G = 0.0
        c, theta = None, None
        for x in levels:
            if G <= B + EPS < G + cost[x] + EPS and cost[x] > 0:
                c, theta = x, h * (B - G) / cost[x]
                break
            G += cost[x]
        assert c is not None and c < 1
    def q(x):
        x = round(x, 12)
        return h if x > c else (theta if x == c else 0.0)
    C = F = 0.0
    for w in range(n):
        miss = 1.0
        for t in range(N):
            p = q(eta[t][w])
            if Y[t][w] > 0:
                miss *= (1 - p)
            else:
                F += scen[w][0] * p
        C += scen[w][0] * (1 - miss)
    return C, F


def random_model(rng):
    while True:
        n = rng.randint(3, 8)
        N = rng.choice((2, 3, 4))
        L = rng.choice((0, 1))
        H = rng.randint(L + 1, L + N)
        scen = []
        for _ in range(n):
            T = None if rng.random() < 0.3 else rng.randint(1, N + H)
            scen.append([rng.random() + 0.05, T])
        s = sum(m for m, _ in scen)
        scen = [(m / s, T) for m, T in scen]
        sig = [[rng.randint(0, 1) if rng.random() < 0.6 else 0 for _ in range(N)] for _ in range(n)]
        for w in range(n):  # tarix onsetga bog'liq signal beradi
            T = scen[w][1]
            for t in range(N):
                if rng.random() < 0.5:
                    sig[w][t] = 1 if (T is not None and T <= t + H) else 0
        cells = [[tuple(sig[w][:t + 1]) for w in range(n)] for t in range(N)]
        if sum(len(set(cells[t])) for t in range(N)) <= 12:
            return scen, cells, N, L, H


def main():
    res = {"protocol": "EXPERIMENT_PROTOCOL.md (2026-11-28)"}
    ms = [1, 2, 3, 4, 5, 8, 10, 14, 16, 25, 50, 100, 1000]
    e1 = []
    for m in ms:
        dl = 1 / (1 + math.sqrt(m))
        rmin = min(short_long_ratio(m, k / 10000) for k in range(1, 10000))
        e1.append({"m": m, "L": lower(m), "U": upper(m), "sqrtm_L": math.sqrt(m) * lower(m),
                   "sqrtm_U": math.sqrt(m) * upper(m), "R_lean_d": short_long_ratio(m, dl),
                   "R_min_d": rmin})
    res["E1_E2"] = e1
    # E2 q-mustaqillik: nisbat formulasi q ni o'z ichiga olmaydi; umumiy baholovchi bilan solishtirish
    e2 = []
    for m in (1, 2, 3, 4):
        for qv in (0.1, 0.5, 0.9):
            d = 1 / (1 + math.sqrt(m))
            L0, H0 = 0, m
            scen = [((1 - d) * qv, L0 + 1), ((1 - d) * (1 - qv), None), (d * qv, L0 + m), (d * (1 - qv), None)]
            cells = [[0, 0, 1, 1] for _ in range(m)]
            Y, eta = build(scen, cells, m, L0, H0)
            B = 1 - qv
            opt = opt_value(scen, cells, m, Y, B)
            best = 0.0
            for k in range(0, 2001):
                x = k / 2000
                Cm = Fm = 0.0
                for w in range(4):
                    miss = 1.0
                    for t in range(m):
                        p = x if eta[t][w] > 0 else 0.0
                        if Y[t][w] > 0:
                            miss *= 1 - p
                        else:
                            Fm += scen[w][0] * p
                    Cm += scen[w][0] * (1 - miss)
                if Fm <= B + EPS:
                    best = max(best, Cm)
            e2.append({"m": m, "q": qv, "OPT": opt, "bestMem_grid": best, "ratio_grid": best / opt,
                       "ratio_closed_form": short_long_ratio(m, d)})
    res["E2_crosscheck"] = e2
    # E3
    e3 = {"instances": 0, "opt_pos": 0, "viol_sqrt": 0, "viol_m": 0,
          "min_ratio_sqrt": None, "min_ratio_m": None, "violations": []}
    for seed in range(300):
        rng = random.Random(seed)
        scen, cells, N, L0, H0 = random_model(rng)
        Y, eta = build(scen, cells, N, L0, H0)
        m = max(sum(1 for t in range(N) if Y[t][w] > 0) for w in range(len(scen)))
        fa_total = sum(scen[w][0] * (1 - Y[t][w]) for t in range(N) for w in range(len(scen)))
        for frac in (0.0, 0.25, 0.5, 1.0):
            e3["instances"] += 1
            B = frac * fa_total
            if m == 0:
                continue
            opt = opt_value(scen, cells, N, Y, B)
            if opt <= EPS:
                continue
            e3["opt_pos"] += 1
            Cs, Fs = capped_rule(scen, N, Y, eta, 1 / math.sqrt(m), B)
            C1, F1 = capped_rule(scen, N, Y, eta, 1.0, B)
            assert Fs <= B + 1e-7 and F1 <= B + 1e-7, (seed, frac)
            rs = Cs * (1 + 2 * math.sqrt(m)) / opt
            r1 = C1 * m / opt
            e3["min_ratio_sqrt"] = rs if e3["min_ratio_sqrt"] is None else min(e3["min_ratio_sqrt"], rs)
            e3["min_ratio_m"] = r1 if e3["min_ratio_m"] is None else min(e3["min_ratio_m"], r1)
            if rs < 1 - 1e-7:
                e3["viol_sqrt"] += 1
                e3["violations"].append({"seed": seed, "frac": frac, "kind": "sqrt", "ratio": rs})
            if r1 < 1 - 1e-7:
                e3["viol_m"] += 1
                e3["violations"].append({"seed": seed, "frac": frac, "kind": "1/m", "ratio": r1})
    res["E3"] = e3
    with open(os.path.join(ROOT, "RESULTS.json"), "w") as f:
        json.dump(res, f, indent=1)
    svg(e1)
    print(json.dumps({"E1": [(r["m"], round(r["L"], 4), round(r["R_min_d"], 4), round(r["R_lean_d"], 4),
                              round(r["U"], 4)) for r in e1],
                      "E2": [(r["m"], r["q"], round(r["ratio_grid"], 4), round(r["ratio_closed_form"], 4))
                             for r in e2],
                      "E3": {k: v for k, v in e3.items() if k != "violations"}}, indent=0))


def svg(e1):
    W, Hh, ml, mb = 520, 360, 60, 45
    def px(m):
        return ml + (math.log10(m) / 3.0) * (W - ml - 20)
    def py(v):
        return Hh - mb - ((math.log10(v) + 2.0) / 2.0) * (Hh - mb - 20)
    ms = [10 ** (k / 50) for k in range(0, 151)]
    series = [("L(m) = max(1/m, 1/(1+2√m))", lower, "#1f77b4", ""),
              ("U(m) = 2/(1+√m)", upper, "#d62728", ""),
              ("m^(-1/2)", lambda m: m ** -0.5, "#7f7f7f", "4,3")]
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{Hh}" font-family="Times New Roman" font-size="11">',
             f'<rect x="0" y="0" width="{W}" height="{Hh}" fill="white"/>']
    for k in range(0, 4):
        x = px(10 ** k)
        parts.append(f'<line x1="{x:.1f}" y1="20" x2="{x:.1f}" y2="{Hh-mb}" stroke="#ddd"/>')
        parts.append(f'<text x="{x:.1f}" y="{Hh-mb+15}" text-anchor="middle">{10**k}</text>')
    for v in (0.01, 0.1, 1.0):
        y = py(v)
        parts.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-20}" y2="{y:.1f}" stroke="#ddd"/>')
        parts.append(f'<text x="{ml-6}" y="{y+4:.1f}" text-anchor="end">{v:g}</text>')
    parts.append(f'<text x="{(W+ml)/2:.0f}" y="{Hh-8}" text-anchor="middle">m (bir onsetga qaror oynalari soni)</text>')
    parts.append(f'<text x="14" y="{(Hh-mb)/2:.0f}" transform="rotate(-90 14 {(Hh-mb)/2:.0f})" text-anchor="middle">c*_m chegaralari</text>')
    for i, (name, f, col, dash) in enumerate(series):
        pts = " ".join(f"{px(m):.1f},{py(f(m)):.1f}" for m in ms)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        parts.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="1.6"{da}/>')
        parts.append(f'<text x="{W-200}" y="{40+14*i}" fill="{col}">{name}</text>')
    for r in e1:
        if r["m"] <= 1000:
            parts.append(f'<circle cx="{px(r["m"]):.1f}" cy="{py(r["R_min_d"]):.1f}" r="2.6" fill="#2ca02c"/>')
    parts.append(f'<text x="{W-200}" y="{40+14*3}" fill="#2ca02c">● qisqa/uzun oila minimumi</text>')
    parts.append("</svg>")
    os.makedirs(os.path.join(ROOT, "FIGURES"), exist_ok=True)
    with open(os.path.join(ROOT, "FIGURES", "bounds.svg"), "w") as f:
        f.write("\n".join(parts))


if __name__ == "__main__":
    main()
