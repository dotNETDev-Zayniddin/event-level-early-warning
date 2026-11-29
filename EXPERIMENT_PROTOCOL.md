# CONFERENCE-001 — oldindan belgilangan hisoblash protokoli (A nomzod)

**Sana:** 2026-11-28. Protokol skript ishga tushirilishidan **oldin** yozildi va natijalarni ko'rgandan keyin o'zgartirilmaydi. O'zgartirish kerak bo'lsa, PROTOCOL-v2 sifatida yoziladi.

**Maqsad.** Nazariy natijani tasvirlash va tekshirish. Bu real kiberhujum ma'lumoti ustida qilingan tajriba emas va empirik aniqlik o'lchanmaydi.

**Muhit.**
- Python 3 (standart kutubxona), tashqi paketlar yo'q.
- Skript: `scripts/r004_numeric.py`, ishga tushirish buyrug'i: `python3 -I scripts/r004_numeric.py`.
- Chiqishlar: `RESULTS.json` va `FIGURES/*.svg`.
- Tasodifiylik faqat `random.Random(seed)` orqali, seed 0..299.

## E1. Chegaralar jadvali
- m ∈ {1, 2, 3, 4, 5, 8, 10, 14, 16, 25, 50, 100, 1000}.
- Hisoblanadi: L(m) = max(1/m, 1/(1+2√m)), U(m) = 2/(1+√m), √m·L(m), √m·U(m).
- m = 14 tasvir uchun olingan: 60 s qadam va W = 840 s da bir onsetga 14 ta qaror oynasi to'g'ri keladi.

## E2. Qisqa/uzun konstruksiyaning aniq qiymati
- Model `shortLong`: d — uzun tur ulushi, onset ehtimoli q.
- Nisbat q ga bog'liq emasligi ko'rsatiladi: q ∈ {0,1; 0,5; 0,9}.
- **Eng yaxshi xotirasiz qoida.** Unda y = φ(0) = 0 optimal, chunki y faqat xarajat qo'shadi. x = φ(q) ni budjet x(1 + d(m−1)) ≤ 1 bo'yicha maksimal tanlanadi.
- **Aniq qiymat:** R(m,d) = (1−d)x* + d(1−(1−x*)^m), x* = min(1, 1/(1+d(m−1))).
- Hisobot uchun ikki qiymat:
  - (i) R(m, 1/(1+√m)) — Lean'dagi tanlov;
  - (ii) min_d R(m,d), d bo'yicha 10⁴ nuqtali to'rda — shu oila ichidagi eng yomon qiymat.
- Ular U(m) va L(m) bilan solishtiriladi.

## E3. Konstruktiv quyi chegaraning kichik modellarda tekshiruvi
Bu isbot emas, faqat sanity tekshiruv.
- **Generator** (seed bo'yicha):
  - |Ω| ∈ {3..8};
  - N ∈ {2,3,4} qaror vaqti;
  - L = 0, H ∈ {1..N};
  - T ∈ {none, 1..N+H};
  - μ tasodifiy, normallangan;
  - tarix: har t da Ω bo'linmasi, oldingisini maydalaydi (filtratsiya).
- **η.** Aniq posterior.
- **m.** Modeldagi eng ko'p kreditli oynalar soni.
- **B.** {0, 0,25, 0,5, 1,0}·FA_total, bunda FA_total — har doim signal berishning yolg'on signal xarajati.
- **OPT(B).** Barcha deterministik sababiy siyosatlar sanab chiqiladi (≤ 2^12). Ularning (FA, C) nuqtalarining yuqori botiq qobig'i B nuqtada olinadi: chekli aralashma, aniq.
- **ALG.** Isbotdagi qoida: h = 1/√m kesilgan ostona, ν o'lchovi bo'yicha (c, θ) kesimi (`exists_cut` konstruksiyasi). Shuningdek h = 1 ostonasi (1/m bahosi uchun). Qamrov mahsulot formulasidan aniq hisoblanadi.
- **Tekshiruv.** OPT > 0 bo'lgan barcha holatlarda ikki shart tekshiriladi:
  - C_alg(h=1/√m) ≥ OPT/(1+2√m);
  - C_alg(h=1) ≥ OPT/m.
- **Hisobot:**
  - barcha holatlar soni, OPT > 0 holatlar soni;
  - minimal nisbat (C_alg·(1+2√m)/OPT va C_alg·m/OPT);
  - buzilishlar soni.

  **Faqat muvaffaqiyatli holatlar tanlanmaydi.** Buzilish chiqsa, u to'liq parametrlari bilan yoziladi.

## E4. Grafik
FIGURES/bounds.svg (log–log o'qlar): L(m), U(m), R(m, 1/(1+√m)), min_d R(m,d) va m^{−1/2}.
