#!/usr/bin/env python3
"""1-rasm (c*_m chegaralari) ni RESULTS.json dan SVG ko'rinishida chizadi. Tashqi paketlar kerak emas.

Ishlatish (CONFERENCE-001 papkasidan):
    python3 -I scripts/plot_bounds.py en   ->  FIGURES/bounds_en.svg
    python3 -I scripts/plot_bounds.py uz   ->  FIGURES/bounds_uz.svg
Oldin `python3 -I scripts/r004_numeric.py` RESULTS.json ni yaratgan bo'lishi kerak.
Egri chiziqlar formuladan (L, U, m^-1/2), yashil nuqtalar RESULTS.json dagi E1_E2[*].R_min_d dan.
"""
import json
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LABELS = {
    "en": {"x": "m (decision windows per onset)", "y": "bounds on c*_m",
           "L": "L(m) = max(1/m, 1/(1+2√m))", "U": "U(m) = 2/(1+√m)",
           "ref": "m^(−1/2)", "dots": "short/long family minimum"},
    "uz": {"x": "m (bir onsetga qaror oynalari soni)", "y": "c*_m chegaralari",
           "L": "L(m) = max(1/m, 1/(1+2√m))", "U": "U(m) = 2/(1+√m)",
           "ref": "m^(−1/2)", "dots": "qisqa/uzun oila minimumi"},
}


def lower(m):
    return max(1.0 / m, 1.0 / (1.0 + 2.0 * math.sqrt(m)))


def upper(m):
    return 2.0 / (1.0 + math.sqrt(m))


def main(lang):
    lab = LABELS[lang]
    res = json.load(open(os.path.join(ROOT, "RESULTS.json"), encoding="utf-8"))
    W, H, ml, mb = 520, 360, 60, 45

    def px(m):
        return ml + (math.log10(m) / 3.0) * (W - ml - 20)

    def py(v):
        return H - mb - ((math.log10(v) + 2.0) / 2.0) * (H - mb - 20)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
           'font-family="Times New Roman" font-size="11">',
           f'<rect x="0" y="0" width="{W}" height="{H}" fill="white"/>']
    for k in range(4):
        x = px(10 ** k)
        out.append(f'<line x1="{x:.1f}" y1="20" x2="{x:.1f}" y2="{H-mb}" stroke="#ddd"/>')
        out.append(f'<text x="{x:.1f}" y="{H-mb+15}" text-anchor="middle">{10**k}</text>')
    for v in (0.01, 0.1, 1.0):
        y = py(v)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-20}" y2="{y:.1f}" stroke="#ddd"/>')
        out.append(f'<text x="{ml-6}" y="{y+4:.1f}" text-anchor="end">{v:g}</text>')
    out.append(f'<line x1="{ml}" y1="{H-mb}" x2="{W-20}" y2="{H-mb}" stroke="#000"/>')
    out.append(f'<line x1="{ml}" y1="20" x2="{ml}" y2="{H-mb}" stroke="#000"/>')
    out.append(f'<text x="{(W+ml)/2:.0f}" y="{H-8}" text-anchor="middle">{lab["x"]}</text>')
    out.append(f'<text x="14" y="{(H-mb)/2:.0f}" transform="rotate(-90 14 {(H-mb)/2:.0f})" '
               f'text-anchor="middle">{lab["y"]}</text>')
    ms = [10 ** (k / 50) for k in range(151)]
    series = [(lab["L"], lower, "#1f77b4", ""), (lab["U"], upper, "#d62728", ""),
              (lab["ref"], lambda m: m ** -0.5, "#7f7f7f", "4,3")]
    for i, (name, f, col, dash) in enumerate(series):
        pts = " ".join(f"{px(m):.1f},{py(f(m)):.1f}" for m in ms)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="1.6"{da}/>')
        out.append(f'<text x="{W-200}" y="{40+14*i}" fill="{col}">{name}</text>')
    for r in res["E1_E2"]:
        out.append(f'<circle cx="{px(r["m"]):.1f}" cy="{py(r["R_min_d"]):.1f}" r="2.6" fill="#2ca02c"/>')
    out.append(f'<text x="{W-200}" y="{40+14*3}" fill="#2ca02c">● {lab["dots"]}</text>')
    out.append("</svg>")
    os.makedirs(os.path.join(ROOT, "FIGURES"), exist_ok=True)
    path = os.path.join(ROOT, "FIGURES", f"bounds_{lang}.svg")
    open(path, "w", encoding="utf-8").write("\n".join(out))
    print(path)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "en")
