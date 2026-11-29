import Mathlib
import CyberLean.R004Rate

/-!
# R004-K01 (R004-CLOSURE): quyi va yuqori chegara uchun yagona formal model

Manba: `research/rounds/R004/audit/TASK.md` §2, `research/rounds/R004/audit/MODEL.md`.
Bu fayl faqat **ta'riflarni** beradi. Quyi chegara `R004K01Lower.lean` da, yuqori chegara
`R004K01Upper.lean` da, `c*_m` haqidagi yakuniy teoremalar `R004K01Main.lean` da.
Ikkala chegara aynan shu ta'riflardan foydalanadi.

* **Ehtimollik fazosi.** Chekli `Ω`, vaznlar `μ ≥ 0`, `∑ μ = 1` (diskret ehtimollik fazosi).
* **Birinchi onset** `T : Ω → Option ℕ` (`none` — hujum yo'q). Vaqt diskret: `ℕ`.
* **Qaror vaqtlari** `t : Fin N`.
* **Sababiy tarix** `hist t : Ω → I`. U `F_t` ni hosil qiladi va kamaymaydi:
  `hist t` tengligi `s ≤ t` uchun `hist s` tengligini beradi (`causal`).
* **Oyna** `InWin L H t T` : `t + L < T ≤ t + H`.
* **Haqiqiy posterior** `eta t ω = P(Y_t = 1 | hist t = hist t ω)` (chekli fazoda aniq nisbat).
* **Xotirasiz monoton tasodifiy siyosat** `φ : ℝ → [0,1]`, monoton. `t` da signal ehtimoli
  `φ (eta t ω)`. Tangalar har `t` uchun mustaqil: mahsulot qonuni `R004Rate.coinW`.
* **Sababiy tarixli siyosat.** Deterministik `a t : I → Bool` larning chekli aralashmasi
  (randomizatsiya `Ω` dan mustaqil).
* **Yolg'on signal**: `Y_t = 0` bo'lgan oynadagi signal. Xarajat — ularning kutilgan soni.
* **Qamrov**: onset kamida bitta signal oynasiga tushsa, bitta kredit.
* **m** — har `ω` da onsetni qamray oladigan qaror vaqtlari soni `≤ m` (`InClass`).
* **OPT**, **bestMem** — `sSup`; `cstar m` — `OPT > 0` bo'lgan barcha model va budjetlar
  bo'yicha `bestMem / OPT` ning `sInf` i.

Lean faqat yozilgan ta'riflar va teoremalarni tekshiradi; yangilik va real tarmoqdagi
bashorat sifati tekshirilmaydi.
-/

namespace CyberLean
namespace R004K01

open Finset Classical

/-- Ogohlantirish oynasi: `t` dagi signal onset `n` ni qamraydi ⇔ `t + L < n ≤ t + H`.
`none` (hujum yo'q) hech qachon qamralmaydi. -/
def InWin (L H t : ℕ) : Option ℕ → Prop
  | none => False
  | some n => t + L < n ∧ n ≤ t + H

/-- Chekli diskret ehtimollik fazosidagi erta ogohlantirish modeli. -/
structure AlertModel where
  /-- Stsenariylar (ehtimollik fazosi nuqtalari). -/
  Ω : Type
  [fin : Fintype Ω]
  /-- Kuzatiladigan tarix qiymatlari. -/
  I : Type
  /-- Qaror vaqtlari soni: `t ∈ {0, …, N-1}`. -/
  N : ℕ
  L : ℕ
  H : ℕ
  hLH : L < H
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- Birinchi hujum boshlanish vaqti (`none` — hujum yo'q). -/
  T : Ω → Option ℕ
  /-- `t` paytgacha mavjud axborot `F_t`. -/
  hist : Fin N → Ω → I
  /-- Axborot kamaymaydi (filtratsiya): `t` dagi tarix `s ≤ t` dagi tarixni aniqlaydi. -/
  causal : ∀ s t : Fin N, s ≤ t → ∀ ω ω', hist t ω = hist t ω' → hist s ω = hist s ω'

attribute [instance] AlertModel.fin

variable (M : AlertModel)

/-- `Y_t(ω) = 1{T(ω) ∈ (t+L, t+H]}`. -/
noncomputable def Y (t : Fin M.N) (ω : M.Ω) : ℝ :=
  if InWin M.L M.H t (M.T ω) then 1 else 0

/-- `hist t` tolasining ehtimol massasi `P(hist t = hist t ω)`. -/
noncomputable def cellMass (t : Fin M.N) (ω : M.Ω) : ℝ :=
  ∑ x, if M.hist t x = M.hist t ω then M.μ x else 0

/-- Haqiqiy shartli posterior `η_t(ω) = P(Y_t = 1 | F_t)(ω)`. Massa nol bo'lsa `0`. -/
noncomputable def eta (t : Fin M.N) (ω : M.Ω) : ℝ :=
  (∑ x, if M.hist t x = M.hist t ω then M.μ x * Y M t x else 0) / cellMass M t ω

/-- Xotirasiz, vaqtga bog'liq bo'lmagan, monoton, tasodifiy qoida `φ(η_t)`. -/
structure Memoryless where
  φ : ℝ → ℝ
  mono : Monotone φ
  nonneg : ∀ x, 0 ≤ φ x
  le_one : ∀ x, φ x ≤ 1

/-- Berilgan signal yo'lida onset qamralganmi (`1`) yoki yo'q (`0`). -/
noncomputable def covered (alarm : Fin M.N → Bool) (ω : M.Ω) : ℝ :=
  if ∃ t, alarm t = true ∧ InWin M.L M.H t (M.T ω) then 1 else 0

/-- Berilgan signal yo'lidagi yolg'on signallar soni. -/
noncomputable def falseCount (alarm : Fin M.N → Bool) (ω : M.Ω) : ℝ :=
  ∑ t, (if alarm t = true then (1 : ℝ) else 0) * (1 - Y M t ω)

/-- Mustaqil tasodifiylashtirish: `ω` berilganda tangalar `b t` mustaqil,
`P(b t = true) = φ (eta t ω)` (mahsulot qonuni). -/
noncomputable def coinLaw (φ : Memoryless) (ω : M.Ω) (b : Fin M.N → Bool) : ℝ :=
  R004Rate.coinW (fun t => φ.φ (eta M t ω)) b

/-- Xotirasiz qoidaning kutilgan qamrovi (`(ω, b)` qo'shma qonuni bo'yicha). -/
noncomputable def C_mem (φ : Memoryless) : ℝ :=
  ∑ ω, M.μ ω * ∑ b, coinLaw M φ ω b * covered M b ω

/-- Xotirasiz qoidaning kutilgan yolg'on signallari soni. -/
noncomputable def FA_mem (φ : Memoryless) : ℝ :=
  ∑ ω, M.μ ω * ∑ b, coinLaw M φ ω b * falseCount M b ω

/-- Deterministik sababiy siyosat: `t` da qaror faqat `hist t` ga bog'liq. -/
abbrev DetPolicy := (t : Fin M.N) → M.I → Bool

/-- Deterministik siyosatning `ω` dagi signal yo'li. -/
def detAlarm (a : DetPolicy M) (ω : M.Ω) : Fin M.N → Bool := fun t => a t (M.hist t ω)

/-- Tarixni hisobga oluvchi tasodifiy sababiy siyosat: deterministik sababiy siyosatlarning
chekli aralashmasi (randomizatsiya `Ω` dan mustaqil). -/
structure CausalPolicy where
  k : ℕ
  w : Fin k → ℝ
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j, w j = 1
  a : Fin k → DetPolicy M

/-- Sababiy siyosatning kutilgan qamrovi. -/
noncomputable def C_causal (π : CausalPolicy M) : ℝ :=
  ∑ j, π.w j * ∑ ω, M.μ ω * covered M (detAlarm M (π.a j) ω) ω

/-- Sababiy siyosatning kutilgan yolg'on signallari soni. -/
noncomputable def FA_causal (π : CausalPolicy M) : ℝ :=
  ∑ j, π.w j * ∑ ω, M.μ ω * falseCount M (detAlarm M (π.a j) ω) ω

/-- Maksimal qaror imkoniyatlari: har `ω` da onsetni qamray oladigan vaqtlar soni `≤ m`. -/
def InClass (m : ℕ) : Prop :=
  ∀ ω, (univ.filter fun t : Fin M.N => InWin M.L M.H t (M.T ω)).card ≤ m

/-- Optimal sababiy qiymat: budjetga mos (`E FA ≤ B`) sababiy siyosatlar qamrovining `sSup` i. -/
noncomputable def OPT (B : ℝ) : ℝ :=
  sSup {c | ∃ π : CausalPolicy M, FA_causal M π ≤ B ∧ c = C_causal M π}

/-- Budjetga mos xotirasiz monoton qoidalar qamrovining `sSup` i. -/
noncomputable def bestMem (B : ℝ) : ℝ :=
  sSup {c | ∃ φ : Memoryless, FA_mem M φ ≤ B ∧ c = C_mem M φ}

/-- `m` sinfidagi barcha (model, budjet) juftliklari uchun nisbatlar; `OPT = 0` chiqarib tashlanadi. -/
def ratioSet (m : ℕ) : Set ℝ :=
  {r | ∃ (M : AlertModel) (B : ℝ), 0 ≤ B ∧ InClass M m ∧ 0 < OPT M B ∧
        r = bestMem M B / OPT M B}

/-- `c*_m = inf_{(M,B): OPT>0} sup_{φ} C_φ / OPT`. -/
noncomputable def cstar (m : ℕ) : ℝ := sInf (ratioSet m)

end R004K01
end CyberLean
