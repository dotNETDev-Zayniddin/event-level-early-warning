import Mathlib
import CyberLean.R004Rate
import CyberLean.R004K01Model

/-!
# R004-K01 (R004-CLOSURE): yuqori chegara `c*_m ≤ 2/(1+√m)` aniq modeldan

Manba: `research/rounds/R004/audit/TASK.md` §4, `research/rounds/R004/audit/MODEL.md` §2.2,
`research/rounds/R004/SHARP_RATE.md` §"Yuqori chegara". Ta'riflar faqat
`CyberLean/R004K01Model.lean` dan olinadi (`AlertModel`, `eta`, `Memoryless`, `coinLaw`,
`C_mem`, `FA_mem`, `CausalPolicy`, `C_causal`, `FA_causal`, `InClass`, `OPT`, `bestMem`,
`ratioSet`, `cstar`). Kredit va xarajat formulalari bu yerda **ta'riflardan hisoblanadi**
(mahsulot qonuni `R004Rate.coinW_hit` orqali), faraz sifatida kiritilmaydi.

**Model `shortLong m L H q`.** `Ω = Bool × Bool = (tur, onset bormi)`, `tur = true` — uzun.
`P(uzun) = d = 1/(1+√m)`, `P(onset | tur) = q` (ikkala turda), ya'ni
`μ(τ, o) = P(τ)·P(o)`. Onset vaqti: qisqa turda `T = L+1`, uzun turda `T = L+m`,
onset bo'lmasa `none`. Qaror vaqtlari `t ∈ {0, …, m-1}` (`N = m`), tarix `hist t ω = tur`.

**Doira.** Faqat **diskret vaqt** va chekli ehtimollik fazosi. `L < H` va `m ≤ H − L`
ixtiyoriy natural sonlar (SHARP_RATE dagi `L = 1, H = m+1` — xususiy hol). Uzluksiz vaqt
modeli haqida hech narsa da'vo qilinmaydi. Budjet kutilgan budjet (`E FA ≤ B`).
Lean faqat yozilgan teoremalarni tekshiradi; yangilik va real tarmoqdagi bashorat sifati
tekshirilmaydi.
-/

namespace CyberLean
namespace R004K01

open Finset Classical

/-- Uzun tur ehtimoli `d = 1/(1+√m)` (SHARP_RATE dagi `α`). -/
noncomputable def slD (m : ℕ) : ℝ := 1 / (1 + Real.sqrt m)

/-- `d > 0` (har qanday `m` uchun). -/
lemma slD_pos (m : ℕ) : 0 < slD m := by
  unfold slD; positivity

/-- `m ≥ 1` bo'lsa `d < 1`, ya'ni qisqa tur ham musbat ehtimollikka ega. -/
lemma slD_lt_one {m : ℕ} (hm : 1 ≤ m) : slD m < 1 := by
  unfold slD
  have : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [div_lt_one (by positivity)]; linarith

/-- `d ≤ 1`. -/
lemma slD_le_one (m : ℕ) : slD m ≤ 1 := by
  unfold slD
  rw [div_le_one (by positivity)]
  linarith [Real.sqrt_nonneg (m : ℝ)]

/-- **Qisqa/uzun epizodlar modeli** (MODEL.md §2.2). `Ω = (tur, onset)`,
`μ(τ, o) = P(τ)·P(o)`, `P(uzun) = d = 1/(1+√m)`, `P(onset) = q`.
`T(qisqa, onset) = L+1`, `T(uzun, onset) = L+m`, onset yo'q bo'lsa `none`.
`N = m` qaror vaqti, `hist t ω = tur` (tur boshida ma'lum, onset bit hech qachon kuzatilmaydi).
`μ_sum` va `causal` shu yerda isbotlanadi (haqiqiy ehtimollik modeli va filtratsiya). -/
@[reducible] noncomputable def shortLong (m L H : ℕ) (hLH : L < H) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    AlertModel where
  Ω := Bool × Bool
  I := Bool
  N := m
  L := L
  H := H
  hLH := hLH
  μ := fun ω => (if ω.1 then slD m else 1 - slD m) * (if ω.2 then q else 1 - q)
  μ_nonneg := by
    intro ω
    have h1 := slD_pos m
    have h2 := slD_le_one m
    apply mul_nonneg
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  μ_sum := by
    rw [Fintype.sum_prod_type]
    simp; ring
  T := fun ω => if ω.2 then some (if ω.1 then L + m else L + 1) else none
  hist := fun _ ω => ω.1
  causal := fun _ _ _ _ _ h => h

/-- Sababiy etalon siyosat (`CausalPolicy`): «faqat `t = 0` da signal». U tarixdan foydalanmaydi,
faqat vaqtga (soatga) qaraydi. Demak bu misoldagi uzilish xotirasiz qoidaning **vaqtga bog'liq
emasligidan** keladi (R004-CLOSURE lean_audit N1).
Bitta deterministik komponentli (`k = 1`, `w = 1`) `CausalPolicy`. -/
@[reducible] noncomputable def slRef (m L H : ℕ) (hLH : L < H) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    CausalPolicy (shortLong m L H hLH q hq hq1) where
  k := 1
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by simp
  a := fun _ t _ => decide ((t : ℕ) = 0)

namespace UpperAux

/-- Hech qachon signal bermaydigan xotirasiz qoida `φ ≡ 0` (`bestMem` to'plami bo'sh
emasligi uchun guvoh). -/
def zeroMem : Memoryless where
  φ := fun _ => 0
  mono := monotone_const
  nonneg := fun _ => le_rfl
  le_one := fun _ => zero_le_one

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Marginal.** Mahsulot qonunida `P(b w = true) = p w`. `R004Rate.coinW_hit` dan
`s = {w}` bilan hisoblanadi. -/
lemma coin_marg (p : W → ℝ) (w : W) :
    ∑ b, R004Rate.coinW p b * (if b w = true then (1:ℝ) else 0) = p w := by
  have h := R004Rate.coinW_hit p {w}
  simpa using h

/-- **Kutilgan signallar yig'indisi (chiziqlilik).** `E_b Σ_t 1[b t]·c t = Σ_t p t · c t`,
mahsulot qonuni marginallaridan hisoblanadi. -/
lemma coin_false (p : W → ℝ) (c : W → ℝ) :
    ∑ b, R004Rate.coinW p b * ∑ t, (if b t = true then (1:ℝ) else 0) * c t
      = ∑ t, p t * c t := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  rw [← coin_marg p t, sum_mul]
  apply sum_congr rfl; intro b _; ring

/-- `m ≥ 1` da `Σ_{t<m} (t = 0 ? a : b) = a + (m-1)·b`. -/
lemma sum_fin_ite_zero {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ∑ t : Fin m, (if (t:ℕ) = 0 then a else b) = a + ((m:ℝ) - 1) * b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp

/-- Har qanday modelda xotirasiz qoida qamrovi manfiy emas (tangalar qonuni manfiy emas). -/
lemma C_mem_nonneg (M : AlertModel) (φ : Memoryless) : 0 ≤ C_mem M φ := by
  unfold C_mem
  apply sum_nonneg; intro ω _
  apply mul_nonneg (M.μ_nonneg ω)
  apply sum_nonneg; intro b _
  apply mul_nonneg
  · unfold coinLaw R004Rate.coinW
    apply prod_nonneg; intro t _
    have := φ.nonneg (eta M t ω)
    have := φ.le_one (eta M t ω)
    split_ifs <;> linarith
  · unfold covered; split_ifs <;> norm_num

/-- `ratioSet m` quyidan `0` bilan chegaralangan (shuning uchun `cstar m = sInf` ma'noli). -/
lemma ratioSet_bddBelow (m : ℕ) : BddBelow (ratioSet m) := by
  refine ⟨0, ?_⟩
  rintro r ⟨M, B, -, -, hopt, rfl⟩
  apply div_nonneg _ hopt.le
  apply Real.sSup_nonneg
  rintro c ⟨φ, -, rfl⟩
  exact C_mem_nonneg M φ

end UpperAux

section ShortLong

variable (m L H : ℕ) (hLH : L < H) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)

local notation "𝕄" => shortLong m L H hLH q hq hq1

/-- `Ω = Bool × Bool` ustidagi yig'indini to'rt nuqtaga yoyish. -/
lemma sl_sum (f : (𝕄).Ω → ℝ) :
    ∑ ω, f ω = f (true, true) + f (true, false) + (f (false, true) + f (false, false)) := by
  have key : ∀ g : Bool × Bool → ℝ,
      ∑ ω, g ω = g (true, true) + g (true, false) + (g (false, true) + g (false, false)) := by
    intro g; rw [Fintype.sum_prod_type]; simp
  exact key f

variable {m L H hLH q hq hq1}

/-- **Konstruksiya haqiqiy ehtimollik modeli.** `P(uzun) = d`, `P(qisqa) = 1 − d`,
`0 < d < 1`, va har bir tur ichida `P(onset ∧ tur) = P(tur)·q`, ya'ni `P(onset | tur) = q`.
(`μ ≥ 0`, `Σ μ = 1` modelning o'zida isbotlangan.) Faraz: `m ≥ 1`. -/
theorem shortLong_law (hm : 1 ≤ m) :
    (𝕄).μ (true, true) + (𝕄).μ (true, false) = slD m ∧
    (𝕄).μ (false, true) + (𝕄).μ (false, false) = 1 - slD m ∧
    0 < slD m ∧ slD m < 1 ∧
    ∀ τ : Bool, (𝕄).μ (τ, true) = ((𝕄).μ (τ, true) + (𝕄).μ (τ, false)) * q := by
  refine ⟨by simp; ring, by simp; ring, slD_pos m, slD_lt_one hm, ?_⟩
  intro τ
  cases τ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- **Onset vaqtlari.** Qisqa onset `L+1`, uzun onset `L+m`, onset yo'q — `none`. -/
theorem shortLong_T (τ o : Bool) :
    (𝕄).T (τ, o) = if o = true then some (if τ = true then L + m else L + 1) else none := rfl

/-- **Kelajakdagi axborot ishlatilmaydi.** Har bir `t` dagi tarix faqat turga bog'liq:
onset bo'ladimi-yo'qmi (`o`) — hech qaysi qaror vaqtida kuzatilmaydi. -/
theorem shortLong_hist_blind (t : Fin (𝕄).N) (τ o o' : Bool) :
    (𝕄).hist t (τ, o) = (𝕄).hist t (τ, o') := rfl

/-- **Oyna indikatori.** `Y_t(τ, o) = 1` ⇔ onset bor va (uzun tur yoki `t = 0`).
Faraz: `m ≤ H − L` (uzun onset `L+m` barcha `t < m` oynasida). `L < H` modelda. -/
lemma sl_Y (hmHL : m ≤ H - L) (t : Fin m) (ω : Bool × Bool) :
    Y 𝕄 t ω = if ω.2 = true ∧ (ω.1 = true ∨ (t : ℕ) = 0) then 1 else 0 := by
  have ht := t.isLt
  obtain ⟨τ, o⟩ := ω
  unfold Y
  cases τ <;> cases o <;> simp [shortLong, InWin]
  · by_cases h : (t : ℕ) = 0 <;> simp [h]; omega
  · omega

/-- **Posteriorlar (`shortLong_eta`).** Haqiqiy shartli posterior
`η_t(ω) = P(Y_t = 1 | hist_t = hist_t ω)` (Model ta'rifi, aniq nisbat):
uzun tur — barcha `t < m` da `q`; qisqa tur — `t = 0` da `q`, `t ≥ 1` da `0`.
Farazlar: `m ≥ 1`, `m ≤ H − L`, `0 < q < 1`. -/
theorem shortLong_eta (hm : 1 ≤ m) (hmHL : m ≤ H - L) (t : Fin (𝕄).N) (ω : (𝕄).Ω) :
    eta 𝕄 t ω = if ω.1 = true then q else (if (t : ℕ) = 0 then q else 0) := by
  have hd0 := slD_pos m
  have hd1 := slD_lt_one hm
  unfold eta cellMass
  rw [sl_sum, sl_sum]
  simp only [sl_Y hmHL]
  obtain ⟨τ, o⟩ := ω
  have hd1' : (1 - slD m) ≠ 0 := by linarith
  cases τ <;> simp
  · rw [show (1 - slD m) * q + (1 - slD m) * (1 - q) = 1 - slD m by ring]
    split_ifs
    · field_simp
    · simp
  · rw [show slD m * q + slD m * (1 - q) = slD m by ring]
    field_simp

/-- Onset bo'lmasa hech bir signal qamrov bermaydi. -/
lemma sl_covered_none (alarm : Fin (𝕄).N → Bool) (τ : Bool) :
    covered 𝕄 alarm (τ, false) = 0 := by
  unfold covered; simp [InWin]

/-- Qisqa onset (`T = L+1`) faqat `t = 0` dagi signal bilan qamraladi. -/
lemma sl_covered_short (hm : 1 ≤ m) (alarm : Fin (𝕄).N → Bool) :
    covered 𝕄 alarm (false, true)
      = if ∃ w ∈ ({⟨0, hm⟩} : Finset (Fin m)), alarm w = true then 1 else 0 := by
  unfold covered
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨t, ht, hw⟩
    simp [InWin] at hw
    refine ⟨t, ?_, ht⟩
    simp only [mem_singleton]; ext; simp; omega
  · rintro ⟨t, ht, hw⟩
    refine ⟨t, hw, ?_⟩
    simp only [mem_singleton] at ht; subst ht; simp [InWin]; omega

/-- Uzun onset (`T = L+m`) har bir `t < m` dagi signal bilan qamraladi (`m ≤ H − L`). -/
lemma sl_covered_long (hmHL : m ≤ H - L) (alarm : Fin (𝕄).N → Bool) :
    covered 𝕄 alarm (true, true)
      = if ∃ w ∈ (univ : Finset (Fin m)), alarm w = true then 1 else 0 := by
  unfold covered
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨t, ht, -⟩
    exact ⟨t, mem_univ _, ht⟩
  · rintro ⟨t, -, hw⟩
    refine ⟨t, hw, ?_⟩
    have := t.isLt
    simp [InWin]; omega

/-- Qisqa-onset nuqtasida qamrov ehtimoli `φ(q)` (mahsulot qonunidan, `coinW_hit`). -/
lemma sl_hit_short (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ b, coinLaw 𝕄 φ (false, true) b * covered 𝕄 b (false, true) = φ.φ q := by
  simp_rw [sl_covered_short hm]
  unfold coinLaw
  have h := R004Rate.coinW_hit (fun t : Fin m => φ.φ (eta 𝕄 t (false, true))) {⟨0, hm⟩}
  convert h using 1
  · apply sum_congr rfl; intro b _; congr!
  · rw [prod_singleton, shortLong_eta hm hmHL]; simp

/-- Uzun-onset nuqtasida qamrov ehtimoli `1 − (1 − φ(q))^m` (mustaqil tangalar). -/
lemma sl_hit_long (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ b, coinLaw 𝕄 φ (true, true) b * covered 𝕄 b (true, true) = 1 - (1 - φ.φ q) ^ m := by
  simp_rw [sl_covered_long hmHL]
  unfold coinLaw
  have h := R004Rate.coinW_hit (fun t : Fin m => φ.φ (eta 𝕄 t (true, true))) univ
  convert h using 1
  · apply sum_congr rfl; intro b _; congr!
  · rw [prod_congr rfl (fun w _ => by rw [shortLong_eta hm hmHL])]
    simp

/-- **Xotirasiz qamrov formulasi (hisoblangan, faraz emas).** Har bir `φ : Memoryless` uchun
`C_mem = (1−d)·q·x + d·q·(1 − (1−x)^m)`, bu yerda `x = φ(q)`, `d = 1/(1+√m)`.
`C_mem` ta'rifidan (`ω` bo'yicha yig'indi va `coinLaw` mahsulot qonuni) chiqariladi.
Farazlar: `m ≥ 1`, `m ≤ H − L`, `0 < q < 1`. -/
theorem shortLong_C_mem (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    C_mem 𝕄 φ = (1 - slD m) * q * φ.φ q + slD m * q * (1 - (1 - φ.φ q) ^ m) := by
  unfold C_mem
  rw [sl_sum]
  simp only [sl_covered_none, mul_zero, sum_const_zero, add_zero]
  rw [sl_hit_short hm hmHL, sl_hit_long hm hmHL]
  simp; ring

/-- `ω` berilganda kutilgan yolg'on signallar `Σ_t φ(η_t ω)(1 − Y_t ω)` (marginal chiziqlilik). -/
lemma sl_fa_inner (φ : Memoryless) (ω : (𝕄).Ω) :
    ∑ b, coinLaw 𝕄 φ ω b * falseCount 𝕄 b ω = ∑ t, φ.φ (eta 𝕄 t ω) * (1 - Y 𝕄 t ω) := by
  unfold coinLaw falseCount
  exact UpperAux.coin_false _ _

/-- Uzun-onset nuqtasida yolg'on signal yo'q (`Y ≡ 1`). -/
lemma sl_fa_tt (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (true, true)) * (1 - Y 𝕄 t (true, true)) = 0 := by
  apply sum_eq_zero; intro t _; rw [sl_Y hmHL]; simp

/-- Uzun, onsetsiz nuqtada kutilgan yolg'on signallar `m·φ(q)`. -/
lemma sl_fa_tf (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (true, false)) * (1 - Y 𝕄 t (true, false))
      = (m : ℝ) * φ.φ q := by
  rw [sum_congr rfl (fun t _ => by rw [shortLong_eta hm hmHL, sl_Y hmHL])]
  simp

/-- Qisqa-onset nuqtada kutilgan yolg'on signallar `(m−1)·φ(0)`. -/
lemma sl_fa_ft (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (false, true)) * (1 - Y 𝕄 t (false, true))
      = ((m : ℝ) - 1) * φ.φ 0 := by
  rw [show (∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (false, true)) * (1 - Y 𝕄 t (false, true)))
      = ∑ t : Fin m, (if (t : ℕ) = 0 then 0 else φ.φ 0) from
    sum_congr rfl (fun t _ => by rw [shortLong_eta hm hmHL, sl_Y hmHL]; split_ifs <;> simp_all)]
  rw [UpperAux.sum_fin_ite_zero hm]; ring

/-- Qisqa, onsetsiz nuqtada kutilgan yolg'on signallar `φ(q) + (m−1)·φ(0)`. -/
lemma sl_fa_ff (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    ∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (false, false)) * (1 - Y 𝕄 t (false, false))
      = φ.φ q + ((m : ℝ) - 1) * φ.φ 0 := by
  rw [show (∑ t : Fin (𝕄).N, φ.φ (eta 𝕄 t (false, false)) * (1 - Y 𝕄 t (false, false)))
      = ∑ t : Fin m, (if (t : ℕ) = 0 then φ.φ q else φ.φ 0) from
    sum_congr rfl (fun t _ => by rw [shortLong_eta hm hmHL, sl_Y hmHL]; split_ifs <;> simp_all)]
  rw [UpperAux.sum_fin_ite_zero hm]

/-- **Xotirasiz xarajat formulasi (hisoblangan, faraz emas).** Har bir `φ : Memoryless` uchun
`FA_mem = (1−q)·x·((1−d) + d·m) + (1−d)·(m−1)·y`, bu yerda `x = φ(q)`, `y = φ(0)`.
`FA_mem` ta'rifidan (`falseCount`, `coinLaw`) chiqariladi. Farazlar: `m ≥ 1`, `m ≤ H − L`. -/
theorem shortLong_FA_mem (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless) :
    FA_mem 𝕄 φ = (1 - q) * φ.φ q * ((1 - slD m) + slD m * m)
      + (1 - slD m) * ((m : ℝ) - 1) * φ.φ 0 := by
  unfold FA_mem
  rw [sl_sum]
  rw [sl_fa_inner φ (true, true), sl_fa_inner φ (true, false), sl_fa_inner φ (false, true),
    sl_fa_inner φ (false, false)]
  rw [sl_fa_tt hmHL, sl_fa_tf hm hmHL, sl_fa_ft hm hmHL, sl_fa_ff hm hmHL]
  simp; ring

/-- `d = 1/(1+√m)` da `(1−d) + d·m = √m` (`m ≥ 1`). -/
lemma slD_identity (hm : 1 ≤ m) : (1 - slD m) + slD m * m = Real.sqrt m := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by positivity)
  unfold slD
  field_simp
  nlinarith [hsq]

/-- **Xotirasiz qoidalar uchun kredit chegarasi (`shortLong_mem`).** Har bir xotirasiz
qoida `φ` uchun `FA_mem ≤ 1 − q` bo'lsa, `C_mem ≤ 2q/(1+√m)`.
Isbot: hisoblangan formulalardan `x = φ(q)`, `y = φ(0) ≥ 0`; budjetdan `(1−q)·√m·x ≤ 1−q`,
ya'ni `√m·x ≤ 1`; `C_mem ≤ (1−d)qx + dq = q(√m·x + 1)/(1+√m) ≤ 2q/(1+√m)`.
Farazlar: `m ≥ 1`, `m ≤ H − L`, `0 < q < 1`. **Kuchliroq:** `φ` ning monotonligi va
`y ≤ x` ishlatilmaydi (faqat `0 ≤ φ ≤ 1`). Chegara bu modelda aniq emas
(`1 − (1−x)^m ≤ 1` bahosi ishlatilgan). -/
theorem shortLong_mem (hm : 1 ≤ m) (hmHL : m ≤ H - L) (φ : Memoryless)
    (hFA : FA_mem 𝕄 φ ≤ 1 - q) : C_mem 𝕄 φ ≤ 2 * q / (1 + Real.sqrt m) := by
  rw [shortLong_FA_mem hm hmHL, slD_identity hm] at hFA
  rw [shortLong_C_mem hm hmHL]
  have hx0 := φ.nonneg q
  have hx1 := φ.le_one q
  have hy0 := φ.nonneg 0
  set x := φ.φ q
  set y := φ.φ 0
  set s := Real.sqrt m with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hd1 := slD_le_one m
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hy : 0 ≤ (1 - slD m) * ((m : ℝ) - 1) * y :=
    mul_nonneg (mul_nonneg (by linarith) hm1) hy0
  have hxs : x * s ≤ 1 := by
    have h1 : (1 - q) * (x * s) ≤ (1 - q) * 1 := by nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hpow : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) _
  have h1 : (1 - slD m) * q * x + slD m * q * (1 - (1 - x) ^ m)
      = (s * q * x + q * (1 - (1 - x) ^ m)) / (1 + s) := by
    unfold slD; field_simp; ring
  rw [h1]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hxs hq.le, mul_nonneg hq.le hpow]

/-- Har qanday signal yo'lida qamrov `≤ 1{onset bor}`. -/
lemma sl_covered_le (alarm : Fin (𝕄).N → Bool) (ω : (𝕄).Ω) :
    covered 𝕄 alarm ω ≤ if ω.2 = true then 1 else 0 := by
  obtain ⟨τ, o⟩ := ω
  cases o
  · rw [sl_covered_none]; simp
  · unfold covered; split_ifs <;> simp_all

/-- `P(onset) = q`. -/
lemma sl_mass_onset : ∑ ω : (𝕄).Ω, (𝕄).μ ω * (if ω.2 = true then 1 else 0) = q := by
  rw [sl_sum]; simp; ring

/-- `P(onset yo'q) = 1 − q`. -/
lemma sl_mass_noonset : ∑ ω : (𝕄).Ω, (𝕄).μ ω * (if ω.2 = true then 0 else 1) = 1 - q := by
  rw [sl_sum]; simp; ring

/-- **Har qanday sababiy siyosat qamrovi `≤ q`** (budjetdan qat'i nazar): bitta onsetga
ko'pi bilan bitta kredit va `P(onset) = q`. -/
theorem sl_causal_le (π : CausalPolicy 𝕄) : C_causal 𝕄 π ≤ q := by
  unfold C_causal
  have hin : ∀ j, ∑ ω, (𝕄).μ ω * covered 𝕄 (detAlarm 𝕄 (π.a j) ω) ω ≤ q := by
    intro j
    calc _ ≤ ∑ ω : (𝕄).Ω, (𝕄).μ ω * (if ω.2 = true then 1 else 0) :=
          sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (sl_covered_le _ _) ((𝕄).μ_nonneg ω))
      _ = q := sl_mass_onset
  calc ∑ j, π.w j * _ ≤ ∑ j, π.w j * q :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hin j) (π.w_nonneg j)
    _ = q := by rw [← sum_mul, π.w_sum, one_mul]

/-- Etalon signal yo'li (`t = 0` da signal) har bir onsetni qamraydi. -/
lemma sl_covered_ref (hm : 1 ≤ m) (hmHL : m ≤ H - L) (ω : (𝕄).Ω) :
    covered 𝕄 (fun t => decide ((t : ℕ) = 0)) ω = if ω.2 = true then 1 else 0 := by
  obtain ⟨τ, o⟩ := ω
  cases o
  · rw [sl_covered_none]; simp
  · unfold covered
    simp
    exact ⟨⟨0, hm⟩, rfl, by cases τ <;> simp [InWin] <;> omega⟩

/-- Etalon signal yo'lida yolg'on signallar soni `1{onset yo'q}`. -/
lemma sl_false_ref (hm : 1 ≤ m) (hmHL : m ≤ H - L) (ω : (𝕄).Ω) :
    falseCount 𝕄 (fun t => decide ((t : ℕ) = 0)) ω = if ω.2 = true then 0 else 1 := by
  unfold falseCount
  rw [sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [sl_Y hmHL]; obtain ⟨τ, o⟩ := ω; cases τ <;> cases o <;> simp
  · intro t _ ht
    have : (t : ℕ) ≠ 0 := fun h => ht (Fin.ext h)
    simp [this]
  · simp

/-- **Etalon sababiy siyosat qamrovi `q`.** Farazlar: `m ≥ 1`, `m ≤ H − L`. -/
theorem slRef_C (hm : 1 ≤ m) (hmHL : m ≤ H - L) :
    C_causal 𝕄 (slRef m L H hLH q hq hq1) = q := by
  unfold C_causal
  simp only [slRef, Fin.sum_univ_one, one_mul]
  refine Eq.trans (sum_congr rfl (fun ω _ => ?_)) (@sl_mass_onset m L H hLH q hq hq1)
  rw [← sl_covered_ref hm hmHL ω]
  rfl

/-- **Etalon sababiy siyosat budjetga mos:** `FA = 1 − q = B`. Farazlar: `m ≥ 1`, `m ≤ H − L`. -/
theorem slRef_FA (hm : 1 ≤ m) (hmHL : m ≤ H - L) :
    FA_causal 𝕄 (slRef m L H hLH q hq hq1) = 1 - q := by
  unfold FA_causal
  simp only [slRef, Fin.sum_univ_one, one_mul]
  refine Eq.trans (sum_congr rfl (fun ω _ => ?_)) (@sl_mass_noonset m L H hLH q hq hq1)
  rw [← sl_false_ref hm hmHL ω]
  rfl

/-- **`OPT = q` (`shortLong_opt`).** `B = 1 − q` da optimal sababiy qamrov `q`:
etalon siyosat (`t = 0` da har doim signal) `CausalPolicy`, `FA = 1 − q ≤ B`, `C = q`;
har qanday sababiy siyosat `C ≤ q`. Farazlar: `m ≥ 1`, `m ≤ H − L`, `0 < q < 1`. -/
theorem shortLong_opt (hm : 1 ≤ m) (hmHL : m ≤ H - L) : OPT 𝕄 (1 - q) = q := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨slRef m L H hLH q hq hq1, le_of_eq (slRef_FA hm hmHL), (slRef_C hm hmHL).symm⟩, ?_⟩
  rintro c ⟨π, -, rfl⟩
  exact sl_causal_le π

/-- **`bestMem ≤ 2q/(1+√m)`** (`B = 1 − q`). `sSup` to'plami bo'sh emas (`φ ≡ 0`) va har
bir elementi `shortLong_mem` bilan chegaralangan. Farazlar: `m ≥ 1`, `m ≤ H − L`, `0 < q < 1`. -/
theorem shortLong_bestMem_le (hm : 1 ≤ m) (hmHL : m ≤ H - L) :
    bestMem 𝕄 (1 - q) ≤ 2 * q / (1 + Real.sqrt m) := by
  apply csSup_le
  · refine ⟨C_mem 𝕄 UpperAux.zeroMem, UpperAux.zeroMem, ?_, rfl⟩
    rw [shortLong_FA_mem hm hmHL]; simp [UpperAux.zeroMem]; linarith
  · rintro c ⟨φ, hφ, rfl⟩
    exact shortLong_mem hm hmHL φ hφ

/-- **Qamray oladigan qaror vaqtlari.** Onset yo'q — `∅`; qisqa onset — `{0}`;
uzun onset — barcha `t < m`. Farazlar: `m ≥ 1`, `m ≤ H − L` (`L < H` modelda). -/
theorem shortLong_eligible (hm : 1 ≤ m) (hmHL : m ≤ H - L) (ω : (𝕄).Ω) :
    (univ.filter fun t : Fin (𝕄).N => InWin (𝕄).L (𝕄).H t ((𝕄).T ω)) =
      if ω.2 = true then (if ω.1 = true then univ else {⟨0, hm⟩}) else ∅ := by
  obtain ⟨τ, o⟩ := ω
  ext t
  have ht : (t : ℕ) < m := t.isLt
  cases τ <;> cases o <;> simp [InWin, Fin.ext_iff] <;> omega

/-- **`InClass m` (`shortLong_inClass`).** Har bir `ω` da qamray oladigan vaqtlar soni `≤ m`
(qisqa: faqat `t = 0`; uzun: barcha `t < m`). Eslatma: `N = m` bo'lgani uchun bu
sinf sharti modelda avtomatik ham bajariladi; `shortLong_long_card` uning aniq ekanini ko'rsatadi. -/
theorem shortLong_inClass (hm : 1 ≤ m) (hmHL : m ≤ H - L) : InClass 𝕄 m := by
  intro ω
  rw [shortLong_eligible hm hmHL ω]
  split_ifs
  · simp
  · simp; omega
  · simp

/-- Uzun-onset nuqtasida aynan `m` ta qaror imkoniyati bor (sinf parametri aniq erishiladi). -/
theorem shortLong_long_card (hm : 1 ≤ m) (hmHL : m ≤ H - L) :
    (univ.filter fun t : Fin (𝕄).N => InWin (𝕄).L (𝕄).H t ((𝕄).T (true, true))).card = m := by
  rw [shortLong_eligible hm hmHL]
  simp

/-- **Yuqori chegara (`ratio_upper`).** `m ≥ 1`, `L < H`, `m ≤ H − L`, `0 < q < 1`,
`B = 1 − q`: `bestMem/OPT ≤ 2/(1+√m)`, va bu nisbat `ratioSet m` ga tegishli
(`B ≥ 0`, `InClass m`, `OPT = q > 0`). Formula faraz emas: `C_mem`, `FA_mem`, `OPT`
ta'riflardan hisoblangan. Faqat diskret vaqt, berilgan `L, H` uchun. -/
theorem ratio_upper (hm : 1 ≤ m) (hmHL : m ≤ H - L) :
    bestMem 𝕄 (1 - q) / OPT 𝕄 (1 - q) ≤ 2 / (1 + Real.sqrt m) ∧
      bestMem 𝕄 (1 - q) / OPT 𝕄 (1 - q) ∈ ratioSet m := by
  constructor
  · rw [shortLong_opt hm hmHL, div_le_iff₀ hq]
    calc bestMem 𝕄 (1 - q) ≤ 2 * q / (1 + Real.sqrt m) := shortLong_bestMem_le hm hmHL
      _ = 2 / (1 + Real.sqrt m) * q := by ring
  · exact ⟨𝕄, 1 - q, by linarith, shortLong_inClass hm hmHL,
      by rw [shortLong_opt hm hmHL]; exact hq, rfl⟩

end ShortLong

/-- **`c*_m ≤ 2/(1+√m)`** (`m ≥ 1`). `ratio_upper` ni `L = 0`, `H = m`, `q = 1/2` bilan
qo'llab va `ratioSet m` quyidan chegaralanganidan (`UpperAux.ratioSet_bddBelow`) olinadi.
Diskret vaqt modeli; uzluksiz vaqt da'vo qilinmaydi. -/
theorem shortLong_cstar_le {m : ℕ} (hm : 1 ≤ m) : cstar m ≤ 2 / (1 + Real.sqrt m) := by
  have hLH : 0 < m := hm
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨h1, h2⟩ := ratio_upper (m := m) (L := 0) (H := m) (hLH := hLH) (q := 1 / 2)
    (hq := hq) (hq1 := hq1) hm (by omega)
  exact (csInf_le (UpperAux.ratioSet_bddBelow m) h2).trans h1

end R004K01
end CyberLean
