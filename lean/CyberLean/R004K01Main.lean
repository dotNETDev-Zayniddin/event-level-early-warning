import CyberLean.R004K01Lower
import CyberLean.R004K01Upper

/-!
# R004-K01 (R004-CLOSURE): `c*_m` uchun yakuniy teoremalar

Manba: `research/rounds/R004/audit/TASK.md` §1, §5; `research/rounds/R004/audit/MODEL.md` §2.3.
Ta'riflar: `CyberLean.R004K01` (`R004K01Model.lean`). Quyi chegara `ratioSet_lower`
(`R004K01Lower.lean`), yuqori chegara `ratio_upper` / `shortLong_cstar_le` (`R004K01Upper.lean`).
Ikkala chegara aynan bir xil `AlertModel`, `Memoryless`, `CausalPolicy`, `OPT`, `bestMem`,
`ratioSet`, `cstar` ta'riflariga tegishli.

Doira: chekli diskret ehtimollik fazosi, diskret vaqt, kutilgan yolg'on signal budjeti,
bostirishsiz, har stsenariyda bitta onset, haqiqiy posterior, mustaqil tangalar.
-/

namespace CyberLean
namespace R004K01

open Filter Asymptotics

/-- `ratioSet m` bo'sh emas (`m ≥ 1`): qisqa/uzun model (`L = 0`, `H = m`, `q = 1/2`) guvoh. -/
theorem ratioSet_nonempty {m : ℕ} (hm : 1 ≤ m) : (ratioSet m).Nonempty := by
  have hLH : 0 < m := hm
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨_, h2⟩ := ratio_upper (m := m) (L := 0) (H := m) (hLH := hLH) (q := 1 / 2)
    (hq := hq) (hq1 := hq1) hm (by omega)
  exact ⟨_, h2⟩

/-- **Quyi chegara.** `m ≥ 1` da `max(1/m, 1/(1+2√m)) ≤ c*_m`. -/
theorem cstar_lower {m : ℕ} (hm : 1 ≤ m) :
    max (1 / (m:ℝ)) (1 / (1 + 2 * Real.sqrt m)) ≤ cstar m :=
  le_csInf (ratioSet_nonempty hm) (ratioSet_lower m hm)

/-- **Yuqori chegara.** `m ≥ 1` da `c*_m ≤ 2/(1+√m)`. -/
theorem cstar_upper {m : ℕ} (hm : 1 ≤ m) : cstar m ≤ 2 / (1 + Real.sqrt m) :=
  shortLong_cstar_le hm

/-- **Asosiy teorema (R004-K01).** `m ≥ 1` da `1/(1+2√m) ≤ c*_m ≤ 2/(1+√m)`. -/
theorem cstar_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / (1 + 2 * Real.sqrt m) ≤ cstar m ∧ cstar m ≤ 2 / (1 + Real.sqrt m) :=
  ⟨(le_max_right _ _).trans (cstar_lower hm), cstar_upper hm⟩

/-- **`m = 1` holi.** `c*_1 = 1` (quyi chegara `1/m` dan, yuqori chegara `2/(1+√1) = 1`). -/
theorem cstar_one : cstar 1 = 1 := by
  apply le_antisymm
  · have h := cstar_upper (m := 1) le_rfl
    simpa using h.trans (by norm_num)
  · have h := cstar_lower (m := 1) le_rfl
    exact (le_max_left _ _).trans (by simpa using h)

/-- **Θ(m^{-1/2}), aniq konstantalar bilan.** `m ≥ 1` da
`(1/3)·(1/√m) ≤ c*_m ≤ 2·(1/√m)`. -/
theorem cstar_theta_explicit {m : ℕ} (hm : 1 ≤ m) :
    (1 / 3) * (1 / Real.sqrt m) ≤ cstar m ∧ cstar m ≤ 2 * (1 / Real.sqrt m) := by
  obtain ⟨hlo, hhi⟩ := cstar_bounds hm
  have h1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm
  have hs : 0 < Real.sqrt (m : ℝ) := by linarith
  constructor
  · refine le_trans ?_ hlo
    have : (1 / 3) * (1 / Real.sqrt m) = 1 / (3 * Real.sqrt m) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · refine hhi.trans ?_
    have : 2 * (1 / Real.sqrt m) = 2 / Real.sqrt m := by ring
    rw [this, div_le_div_iff₀ (by positivity) hs]
    linarith

/-- `m^{-1/2}` ning `1/√m` ga tengligi (`m ≥ 0`). -/
theorem rpow_neg_half_eq (m : ℕ) : (m : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt m := by
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, one_div]

/-- **`c*_m = Θ(m^{-1/2})`** (Mathlib `Asymptotics.IsTheta`, `atTop` bo'yicha). -/
theorem cstar_isTheta :
    (fun m : ℕ => cstar m) =Θ[atTop] (fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  constructor
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [hev] with m hm
    obtain ⟨hlo, hhi⟩ := cstar_theta_explicit hm
    have hs : 0 < Real.sqrt (m : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hc : 0 ≤ cstar m := le_trans (by positivity) hlo
    rw [rpow_neg_half_eq, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity)]
    exact hhi
  · refine IsBigO.of_bound 3 ?_
    filter_upwards [hev] with m hm
    obtain ⟨hlo, _⟩ := cstar_theta_explicit hm
    have hs : 0 < Real.sqrt (m : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hc : 0 ≤ cstar m := le_trans (by positivity) hlo
    rw [rpow_neg_half_eq, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity)]
    linarith

end R004K01
end CyberLean
