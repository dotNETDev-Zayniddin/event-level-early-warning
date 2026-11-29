import Mathlib
import CyberLean.R004K01Model

/-!
# R004-K01 (R004-CLOSURE): quyi chegara `max(1/m, 1/(1+2√m)) ≤ bestMem/OPT`

Manba: `research/rounds/R004/audit/MODEL.md` §2.1, `research/rounds/R004/SHARP_RATE.md`
("Konstruktiv quyi chegara"), `research/rounds/R004/audit/TASK.md` §3.

Hamma narsa `CyberLean.R004K01` dagi umumiy ta'riflardan (`R004K01Model.lean`) isbotlanadi:
* kutilgan yolg'on signal formulasi (`FA_mem_eq`, `FA_mem_tower`) va qamrov formulasi
  (`C_mem_eq`) tangalarning mahsulot qonunidan hisoblanadi;
* budjetga mos kesilgan qoida mavjudligi (`exists_cut`) chekli qiymatlar to'plamida
  `min'`/`max'` orqali quriladi (budjet faraz emas);
* `R004Rate.capped_rate_penalty` ko'prik model (`toRate`) orqali har bir deterministik
  komponentga qo'llanadi va aralashma bo'yicha o'rtachalanadi (`capped_vs_causal`);
* `h = 1` uchun Neyman–Pearson bahosi `C_π ≤ m·C_alg` alohida isbotlanadi
  (`np_rate_penalty`, `threshold_vs_causal`);
* `OPT` va `bestMem` ning `sSup` xossalari (bo'sh emas, `≤ 1`) isbotlanadi.

Lean faqat yozilgan teoremalarni yozilgan farazlar ostida tekshiradi; yangilik va real
tarmoqdagi bashorat sifati tekshirilmaydi.
-/

namespace CyberLean
namespace R004K01

open Finset Classical

/-! ## 0. Umumiy yordamchi lemmalar -/

/-- **Norasmiy da'vo (mustaqil tangalarning marginali).** Mahsulot qonunida `t` tangasi
tushish ehtimoli `q t`. Farazlar yo'q (`coinW_hit` dan `s = {t}` bilan). -/
theorem coin_marginal {W : Type*} [Fintype W] [DecidableEq W] (q : W → ℝ) (t : W) :
    ∑ b : W → Bool, R004Rate.coinW q b * (if b t = true then 1 else 0) = q t := by
  have h := R004Rate.coinW_hit q {t}
  simp only [mem_singleton, exists_eq_left, prod_singleton] at h
  rw [show (1:ℝ) - (1 - q t) = q t by ring] at h
  rw [← h]

/-- **Norasmiy da'vo.** `0 ≤ q ≤ 1` bo'lsa, mahsulot qonunining har bir og'irligi manfiy emas. -/
theorem coinW_nonneg {W : Type*} [Fintype W] (q : W → ℝ) (h0 : ∀ w, 0 ≤ q w)
    (h1 : ∀ w, q w ≤ 1) (b : W → Bool) : 0 ≤ R004Rate.coinW q b := by
  unfold R004Rate.coinW
  apply prod_nonneg; intro w _
  split_ifs
  · exact h0 w
  · linarith [h1 w]

/-- **Norasmiy da'vo (kesilgan qoidaning ajralishi).**
`capq c θ h x = h·1[c < x] + θ·1[x = c]`. Farazlar yo'q. -/
theorem capq_split (c θ h x : ℝ) :
    R004Rate.capq c θ h x = (if c < x then h else 0) + θ * (if x = c then 1 else 0) := by
  unfold R004Rate.capq
  by_cases h1 : c < x
  · simp [h1, h1.ne']
  · by_cases h2 : x = c
    · simp [h2]
    · simp [h1, h2]

/-- **Norasmiy da'vo.** `0 ≤ θ ≤ h` bo'lsa, kesilgan qoida `x ↦ capq c θ h x` monoton. -/
theorem capq_mono {c θ h : ℝ} (hθ0 : 0 ≤ θ) (hθh : θ ≤ h) : Monotone (R004Rate.capq c θ h) := by
  intro x y hxy
  unfold R004Rate.capq
  by_cases h1 : c < x
  · have : c < y := lt_of_lt_of_le h1 hxy
    simp [h1, this]
  · by_cases h2 : x = c
    · rw [ite_eq_right h1, ite_eq_left h2]
      by_cases h3 : c < y
      · rw [ite_eq_left h3]; exact hθh
      · have : y = c := le_antisymm (not_lt.mp h3) (h2 ▸ hxy)
        rw [ite_eq_right h3, ite_eq_left this]
    · rw [ite_eq_right h1, ite_eq_right h2]
      split_ifs <;> linarith

/-- **Norasmiy da'vo (Neyman–Pearson nuqtaviy qadami).** `c < 1` va `d·(x - c) ≤ 0` bo'lsa,
`d·x ≤ c/(1-c) · d·(1-x)`. -/
theorem np_point {d x c : ℝ} (hc1 : c < 1) (hd : d * (x - c) ≤ 0) :
    d * x ≤ c / (1 - c) * (d * (1 - x)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-! ## 1. Neyman–Pearson bahosi `R004Rate.Model` umumiyligida (`h = 1`) -/

section NP

variable {Ω W E I : Type*} [Fintype Ω] [Fintype W] [Fintype E]

/-- **Norasmiy da'vo (Neyman–Pearson, `h = 1`).** Chekli ekzogen modelda (hodisalar
`elig` to'plamlari har `ω` da kesishmaydi, `|elig| ≤ m`) aniq posterior bo'yicha
`q(η) = 1[η>c] + θ·1[η=c]` ostona qoidasi va istalgan moslashgan deterministik `a` uchun
`C_opt(a) ≤ m·C_alg + c/(1-c)·(FA_opt(a) - FA_alg)`.

Farazlar: `μ ≥ 0`, `hdisj`, `|elig ω e| ≤ m`, `c < 1`, `0 ≤ θ ≤ 1` (`c ≥ 0` bu tengsizlik
uchun kerak emas; u faqat budjet qadamida, `odds(c) ≥ 0` uchun ishlatiladi).
Isbot: `C_opt ≤ E Σ a·hit = E Σ a·η` (tower); nuqtaviy `(a-q)(η-c) ≤ 0` dan
`E Σ (a-q)η ≤ odds(c)·E Σ (a-q)(1-η)`; `E Σ q·hit ≤ m·C_alg`, chunki har hodisada
`Σ_{w∈elig} q_w ≤ |elig|·(1-∏(1-q_w))`. Manba: R003 `1/m` chegarasi, MODEL.md §2.1. -/
theorem np_rate_penalty {R : R004Rate.Model Ω W E I} (hμ : ∀ ω, 0 ≤ R.μ ω)
    (hdisj : ∀ ω e e', e ≠ e' → Disjoint (R.elig ω e) (R.elig ω e'))
    (m : ℕ) (hm : ∀ ω e, (R.elig ω e).card ≤ m)
    {c θ : ℝ} (hc1 : c < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : W → I → Bool) :
    R004Rate.C_opt R a ≤ m * R004Rate.C_alg R c θ 1 +
      c / (1 - c) * (R004Rate.FA_opt R a - R004Rate.FA_alg R c θ 1) := by
  classical
  have hq0 : ∀ w ω, 0 ≤ R004Rate.qv R c θ 1 w ω :=
    fun w ω => R004Rate.capq_nonneg hθ0 zero_le_one
  have hq1 : ∀ w ω, R004Rate.qv R c θ 1 w ω ≤ 1 :=
    fun w ω => R004Rate.capq_le hθ1 zero_le_one
  have ho0 : ∀ w ω, 0 ≤ R004Rate.optAlarm R a w ω := by
    intro w ω; unfold R004Rate.optAlarm; split_ifs <;> norm_num
  have ho1 : ∀ w ω, R004Rate.optAlarm R a w ω ≤ 1 := by
    intro w ω; unfold R004Rate.optAlarm; split_ifs <;> norm_num
  -- 1-qadam: kredit ≤ haqiqiy signallar soni
  have step1 : R004Rate.C_opt R a ≤
      ∑ ω, R.μ ω * ∑ w, R004Rate.optAlarm R a w ω * R004Rate.hit R w ω := by
    unfold R004Rate.C_opt
    apply sum_le_sum; intro ω _
    apply mul_le_mul_of_nonneg_left _ (hμ ω)
    rw [natCast_card_filter, ← R004Rate.sum_elig_eq hdisj ω (fun w => R004Rate.optAlarm R a w ω)]
    apply sum_le_sum; intro e _
    split_ifs with hex
    · obtain ⟨w, hw, haw⟩ := hex
      have h1 : R004Rate.optAlarm R a w ω = 1 := by
        unfold R004Rate.optAlarm; rw [ite_eq_left haw]
      have := single_le_sum (f := fun w => R004Rate.optAlarm R a w ω)
        (fun w _ => ho0 w ω) hw
      linarith
    · exact sum_nonneg fun w _ => ho0 w ω
  -- 2-qadam: har oyna bo'yicha Neyman–Pearson
  have key : ∀ w, ∑ ω, R.μ ω * R004Rate.optAlarm R a w ω * R004Rate.hit R w ω ≤
      ∑ ω, R.μ ω * R004Rate.qv R c θ 1 w ω * R004Rate.hit R w ω +
      c / (1 - c) * (∑ ω, R.μ ω * R004Rate.optAlarm R a w ω * (1 - R004Rate.hit R w ω) -
        ∑ ω, R.μ ω * R004Rate.qv R c θ 1 w ω * (1 - R004Rate.hit R w ω)) := by
    intro w
    have hoG : ∀ ω ω', R.info w ω = R.info w ω' →
        R004Rate.optAlarm R a w ω = R004Rate.optAlarm R a w ω' := fun ω ω' hi => by
      unfold R004Rate.optAlarm; rw [hi]
    have hqG : ∀ ω ω', R.info w ω = R.info w ω' →
        R004Rate.qv R c θ 1 w ω = R004Rate.qv R c θ 1 w ω' := fun ω ω' hi =>
      R004Rate.qv_congr c θ 1 w hi
    rw [← R004Rate.tower hμ w _ hoG, ← R004Rate.tower hμ w _ hqG,
      ← R004Rate.tower_compl hμ w _ hoG, ← R004Rate.tower_compl hμ w _ hqG]
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro ω _
    have hd : (R004Rate.optAlarm R a w ω - R004Rate.qv R c θ 1 w ω) *
        (R004Rate.post R w ω - c) ≤ 0 := by
      by_cases hgt : c < R004Rate.post R w ω
      · have hq : R004Rate.qv R c θ 1 w ω = 1 := by
          unfold R004Rate.qv R004Rate.capq; rw [ite_eq_left hgt]
        rw [hq]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ho1 w ω]) (by linarith)
      · by_cases heq : R004Rate.post R w ω = c
        · rw [heq, sub_self, mul_zero]
        · have hlt : R004Rate.post R w ω < c := lt_of_le_of_ne (not_lt.mp hgt) heq
          have hq : R004Rate.qv R c θ 1 w ω = 0 := by
            unfold R004Rate.qv R004Rate.capq; rw [ite_eq_right hgt, ite_eq_right heq]
          rw [hq, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (ho0 w ω) (by linarith)
    have hb := mul_le_mul_of_nonneg_left (np_point hc1 hd) (hμ ω)
    nlinarith [hb]
  -- 3-qadam: `E Σ q·hit ≤ m·C_alg`
  have step3 : ∑ ω, R.μ ω * ∑ w, R004Rate.qv R c θ 1 w ω * R004Rate.hit R w ω ≤
      m * R004Rate.C_alg R c θ 1 := by
    rw [R004Rate.C_alg_eq, mul_sum]
    apply sum_le_sum; intro ω _
    rw [← R004Rate.sum_elig_eq hdisj ω (fun w => R004Rate.qv R c θ 1 w ω),
      mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hμ ω)
    rw [mul_sum]
    apply sum_le_sum; intro e _
    have hP0 : 0 ≤ 1 - ∏ w ∈ R.elig ω e, (1 - R004Rate.qv R c θ 1 w ω) := by
      have : ∏ w ∈ R.elig ω e, (1 - R004Rate.qv R c θ 1 w ω) ≤ 1 :=
        prod_le_one₀ (fun w _ => by linarith [hq1 w ω]) (fun w _ => by linarith [hq0 w ω])
      linarith
    calc ∑ w ∈ R.elig ω e, R004Rate.qv R c θ 1 w ω
        ≤ ∑ _w ∈ R.elig ω e, (1 - ∏ w ∈ R.elig ω e, (1 - R004Rate.qv R c θ 1 w ω)) :=
          sum_le_sum fun w hw => R004Rate.one_sub_prod_ge_single (R.elig ω e)
            (fun w => R004Rate.qv R c θ 1 w ω) (fun w _ => hq0 w ω) (fun w _ => hq1 w ω) hw
      _ = (R.elig ω e).card * (1 - ∏ w ∈ R.elig ω e, (1 - R004Rate.qv R c θ 1 w ω)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ m * (1 - ∏ w ∈ R.elig ω e, (1 - R004Rate.qv R c θ 1 w ω)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm ω e) hP0
  -- yig'ish
  have E1 : ∑ ω, R.μ ω * ∑ w, R004Rate.optAlarm R a w ω * R004Rate.hit R w ω =
      ∑ w, ∑ ω, R.μ ω * R004Rate.optAlarm R a w ω * R004Rate.hit R w ω := by
    rw [R004Rate.sum_mu_sum_comm]; simp only [mul_assoc]
  have E2 : ∑ ω, R.μ ω * ∑ w, R004Rate.qv R c θ 1 w ω * R004Rate.hit R w ω =
      ∑ w, ∑ ω, R.μ ω * R004Rate.qv R c θ 1 w ω * R004Rate.hit R w ω := by
    rw [R004Rate.sum_mu_sum_comm]; simp only [mul_assoc]
  have E3 : R004Rate.FA_opt R a =
      ∑ w, ∑ ω, R.μ ω * R004Rate.optAlarm R a w ω * (1 - R004Rate.hit R w ω) := by
    unfold R004Rate.FA_opt; rw [R004Rate.sum_mu_sum_comm]; simp only [mul_assoc]
  have E4 : R004Rate.FA_alg R c θ 1 =
      ∑ w, ∑ ω, R.μ ω * R004Rate.qv R c θ 1 w ω * (1 - R004Rate.hit R w ω) := by
    unfold R004Rate.FA_alg; rw [R004Rate.sum_mu_sum_comm]; simp only [mul_assoc]
  have hsum := sum_le_sum (fun w (_ : w ∈ (univ : Finset W)) => key w)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hsum
  rw [E3, E4]
  linarith [step1, step3, E1, E2, hsum]

end NP

/-! ## 2. Ko'prik model: `AlertModel` → `R004Rate.Model` -/

variable (M : AlertModel)

/-- `ω` da onsetni qamray oladigan qaror vaqtlari to'plami `{t : t + L < T ≤ t + H}`. -/
noncomputable def winSet (ω : M.Ω) : Finset (Fin M.N) :=
  univ.filter fun t : Fin M.N => InWin M.L M.H t (M.T ω)

/-- Ko'prik: `W = Fin N`, bitta hodisa (`E = Unit`, bitta onset), `elig = winSet`,
`info = hist`. -/
noncomputable def toRate : R004Rate.Model M.Ω (Fin M.N) Unit M.I where
  μ := M.μ
  elig ω _ := winSet M ω
  info := M.hist

/-- Ko'prik modelning vaznlari `μ` ning o'zi (ta'rifdan). -/
@[simp] lemma toRate_μ : (toRate M).μ = M.μ := rfl
/-- Ko'prik modelda yagona hodisaning `elig` to'plami `winSet` (ta'rifdan). -/
@[simp] lemma toRate_elig (ω : M.Ω) (e : Unit) : (toRate M).elig ω e = winSet M ω := rfl
/-- Ko'prik modelning axboroti `hist` (ta'rifdan). -/
@[simp] lemma toRate_info : (toRate M).info = M.hist := rfl

/-- **Norasmiy da'vo.** Ko'prik modelda `hit = Y` (oyna indikatori). -/
theorem toRate_hit (t : Fin M.N) (ω : M.Ω) : R004Rate.hit (toRate M) t ω = Y M t ω := by
  unfold R004Rate.hit Y
  by_cases hw : InWin M.L M.H t (M.T ω)
  · rw [ite_eq_left hw, ite_eq_left ⟨(), by simp [winSet, hw]⟩]
  · rw [ite_eq_right hw, ite_eq_right]
    rintro ⟨_, he⟩
    simp [winSet] at he
    exact hw he

/-- **Norasmiy da'vo.** Ko'prik modelda aniq posterior `post = eta`. -/
theorem toRate_post (t : Fin M.N) (ω : M.Ω) : R004Rate.post (toRate M) t ω = eta M t ω := by
  unfold R004Rate.post R004Rate.hitMass R004Rate.mass eta cellMass
  simp only [toRate_hit, toRate_μ, toRate_info]
  rfl

/-- **Norasmiy da'vo.** `0 ≤ Y ≤ 1`. -/
theorem Y_nonneg (t : Fin M.N) (ω : M.Ω) : 0 ≤ Y M t ω := by
  unfold Y; split_ifs <;> norm_num

/-- **Norasmiy da'vo.** `Y ≤ 1`. -/
theorem Y_le_one (t : Fin M.N) (ω : M.Ω) : Y M t ω ≤ 1 := by
  unfold Y; split_ifs <;> norm_num

/-- **Norasmiy da'vo.** Posterior `0 ≤ η_t ≤ 1` (`μ ≥ 0` dan). -/
theorem eta_nonneg (t : Fin M.N) (ω : M.Ω) : 0 ≤ eta M t ω := by
  rw [← toRate_post]; exact R004Rate.post_nonneg M.μ_nonneg t ω

/-- **Norasmiy da'vo.** `η_t ≤ 1`. -/
theorem eta_le_one (t : Fin M.N) (ω : M.Ω) : eta M t ω ≤ 1 := by
  rw [← toRate_post]; exact R004Rate.post_le_one M.μ_nonneg t ω

/-- **Norasmiy da'vo.** `η_t` faqat `hist t` ga bog'liq (`F_t`-o'lchovli). -/
theorem eta_congr (t : Fin M.N) {ω ω' : M.Ω} (h : M.hist t ω = M.hist t ω') :
    eta M t ω = eta M t ω' := by
  unfold eta cellMass; rw [h]

/-- **Norasmiy da'vo (tower xossasi).** `hist t` bo'yicha o'lchovli har qanday `G` uchun
`E[G·η_t] = E[G·Y_t]`. Farazlar: `G` `hist t` ning funksiyasi. `eta` ta'rifidan isbotlanadi. -/
theorem towerK (t : Fin M.N) (G : M.Ω → ℝ)
    (hG : ∀ ω ω', M.hist t ω = M.hist t ω' → G ω = G ω') :
    ∑ ω, M.μ ω * G ω * eta M t ω = ∑ ω, M.μ ω * G ω * Y M t ω := by
  have h := R004Rate.tower (M := toRate M) M.μ_nonneg t G hG
  simpa only [toRate_post, toRate_hit, toRate_μ] using h

/-- **Norasmiy da'vo (tower, to'ldiruvchi shakl).** `E[G(1-η_t)] = E[G(1-Y_t)]`. -/
theorem towerK_compl (t : Fin M.N) (G : M.Ω → ℝ)
    (hG : ∀ ω ω', M.hist t ω = M.hist t ω' → G ω = G ω') :
    ∑ ω, M.μ ω * G ω * (1 - eta M t ω) = ∑ ω, M.μ ω * G ω * (1 - Y M t ω) := by
  have h := R004Rate.tower_compl (M := toRate M) M.μ_nonneg t G hG
  simpa only [toRate_post, toRate_hit, toRate_μ] using h

/-! ## 3. Xotirasiz qoidaning xarajat va qamrov formulalari -/

/-- **Norasmiy da'vo (kutilgan yolg'on signallar, tangalar bo'yicha marginal).**
`FA_mem φ = Σ_ω μ(ω) Σ_t φ(η_t(ω))·(1 - Y_t(ω))`. Farazlar yo'q: mahsulot qonuni
`coinLaw` dan `coin_marginal` bilan hisoblanadi. -/
theorem FA_mem_eq (φ : Memoryless) :
    FA_mem M φ = ∑ ω, M.μ ω * ∑ t, φ.φ (eta M t ω) * (1 - Y M t ω) := by
  unfold FA_mem
  apply sum_congr rfl; intro ω _
  congr 1
  unfold falseCount coinLaw
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  have hm := coin_marginal (fun t => φ.φ (eta M t ω)) t
  calc ∑ b : Fin M.N → Bool, R004Rate.coinW (fun t => φ.φ (eta M t ω)) b *
        ((if b t = true then 1 else 0) * (1 - Y M t ω))
      = (∑ b : Fin M.N → Bool, R004Rate.coinW (fun t => φ.φ (eta M t ω)) b *
          (if b t = true then 1 else 0)) * (1 - Y M t ω) := by
        rw [sum_mul]; apply sum_congr rfl; intro b _; ring
    _ = φ.φ (eta M t ω) * (1 - Y M t ω) := by rw [hm]

/-- **Norasmiy da'vo (tower shakli).** `FA_mem φ = Σ_ω μ Σ_t φ(η_t)·(1 - η_t)`.
Farazlar yo'q (`towerK_compl`, `G = φ ∘ η_t` `F_t`-o'lchovli). -/
theorem FA_mem_tower (φ : Memoryless) :
    FA_mem M φ = ∑ ω, M.μ ω * ∑ t, φ.φ (eta M t ω) * (1 - eta M t ω) := by
  rw [FA_mem_eq]
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun ω t => M.μ ω * (φ.φ (eta M t ω) * (1 - eta M t ω)))]
  apply sum_congr rfl; intro t _
  have h := towerK_compl M t (fun ω => φ.φ (eta M t ω))
    (fun ω ω' hi => by rw [eta_congr M t hi])
  simp only [← mul_assoc]
  exact h.symm

/-- **Norasmiy da'vo (qamrov formulasi).** `C_mem φ = Σ_ω μ(ω)·(1 - ∏_{t∈winSet ω}(1-φ(η_t)))`,
ya'ni onset kamida bitta mustaqil tanga bilan qamralish ehtimoli. Farazlar yo'q
(`coinW_hit` dan). -/
theorem C_mem_eq (φ : Memoryless) :
    C_mem M φ = ∑ ω, M.μ ω * (1 - ∏ t ∈ winSet M ω, (1 - φ.φ (eta M t ω))) := by
  unfold C_mem coinLaw
  apply sum_congr rfl; intro ω _
  congr 1
  rw [← R004Rate.coinW_hit]
  apply sum_congr rfl; intro b _
  congr 1
  unfold covered
  have hiff : (∃ t, b t = true ∧ InWin M.L M.H t (M.T ω)) ↔ ∃ w ∈ winSet M ω, b w = true := by
    simp only [winSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨t, hb, hw⟩; exact ⟨t, hw, hb⟩
    · rintro ⟨t, hw, hb⟩; exact ⟨t, hb, hw⟩
  by_cases hc : ∃ t, b t = true ∧ InWin M.L M.H t (M.T ω)
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h))]

/-! ## 4. Ko'prik tengliklari -/

/-- Deterministik sababiy siyosatning kutilgan qamrovi `E[covered]`. -/
noncomputable def C_det (a : DetPolicy M) : ℝ := ∑ ω, M.μ ω * covered M (detAlarm M a ω) ω

/-- Deterministik sababiy siyosatning kutilgan yolg'on signallari soni. -/
noncomputable def FA_det (a : DetPolicy M) : ℝ :=
  ∑ ω, M.μ ω * falseCount M (detAlarm M a ω) ω

/-- **Norasmiy da'vo.** Aralashma qamrovi komponentlar qamrovining o'rtachasi (ta'rifdan). -/
theorem C_causal_eq (π : CausalPolicy M) : C_causal M π = ∑ j, π.w j * C_det M (π.a j) := rfl

/-- **Norasmiy da'vo.** Aralashma xarajati komponentlar xarajatining o'rtachasi (ta'rifdan). -/
theorem FA_causal_eq (π : CausalPolicy M) : FA_causal M π = ∑ j, π.w j * FA_det M (π.a j) := rfl

/-- **Norasmiy da'vo.** Ko'prik modelda bitta hodisa (`E = Unit`) uchun `C_opt(a) = C_det(a)`:
kredit soni `0/1` — onset kamida bitta signal oynasiga tushganmi. -/
theorem C_opt_bridge (a : DetPolicy M) : R004Rate.C_opt (toRate M) a = C_det M a := by
  unfold R004Rate.C_opt C_det
  apply sum_congr rfl; intro ω _
  congr 1
  rw [natCast_card_filter, univ_unique, sum_singleton]
  unfold covered detAlarm
  have hiff : (∃ w ∈ (toRate M).elig ω default, a w ((toRate M).info w ω) = true) ↔
      ∃ t, a t (M.hist t ω) = true ∧ InWin M.L M.H t (M.T ω) := by
    simp only [toRate_elig, toRate_info, winSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨t, hw, hb⟩; exact ⟨t, hb, hw⟩
    · rintro ⟨t, hb, hw⟩; exact ⟨t, hw, hb⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-- **Norasmiy da'vo.** Ko'prik modelda `FA_opt(a) = FA_det(a)`. -/
theorem FA_opt_bridge (a : DetPolicy M) : R004Rate.FA_opt (toRate M) a = FA_det M a := by
  unfold R004Rate.FA_opt FA_det falseCount R004Rate.optAlarm detAlarm
  simp only [toRate_hit, toRate_μ, toRate_info]
  rfl

/-- **Norasmiy da'vo.** `φ = capq c θ h` bo'lsa, ko'prik modelda `C_alg = C_mem φ`. -/
theorem C_alg_bridge (φ : Memoryless) {c θ h : ℝ} (hφ : φ.φ = R004Rate.capq c θ h) :
    R004Rate.C_alg (toRate M) c θ h = C_mem M φ := by
  rw [R004Rate.C_alg_eq, C_mem_eq]
  apply sum_congr rfl; intro ω _
  simp only [univ_unique, sum_singleton, toRate_elig, toRate_μ, R004Rate.qv, toRate_post, hφ]

/-- **Norasmiy da'vo.** `φ = capq c θ h` bo'lsa, ko'prik modelda `FA_alg = FA_mem φ`
(tangalar bo'yicha marginal `FA_mem_eq` orqali). -/
theorem FA_alg_bridge (φ : Memoryless) {c θ h : ℝ} (hφ : φ.φ = R004Rate.capq c θ h) :
    R004Rate.FA_alg (toRate M) c θ h = FA_mem M φ := by
  rw [FA_mem_eq]
  unfold R004Rate.FA_alg R004Rate.qv
  simp only [toRate_post, toRate_hit, toRate_μ, hφ]

/-- Ko'prik modelda yagona hodisa: `elig` kesishmasligi trivial. -/
theorem toRate_disj : ∀ (ω : M.Ω) (e e' : Unit), e ≠ e' →
    Disjoint ((toRate M).elig ω e) ((toRate M).elig ω e') :=
  fun _ e e' hne => absurd (Subsingleton.elim e e') hne

/-! ## 5. Aralashma bo'yicha o'rtachalash -/

/-- **Norasmiy da'vo.** Har bir deterministik sababiy `a` uchun
`C_det(a) ≤ K·X + d·(FA_det(a) - F)` bo'lsa, istalgan chekli aralashma `π` uchun ham
`C_π ≤ K·X + d·(FA_π - F)` (jarima chiziqli, og'irliklar `≥ 0`, yig'indisi `1`). -/
theorem mixture_bound (π : CausalPolicy M) (K X d F : ℝ)
    (hcomp : ∀ a : DetPolicy M, C_det M a ≤ K * X + d * (FA_det M a - F)) :
    C_causal M π ≤ K * X + d * (FA_causal M π - F) := by
  rw [C_causal_eq, FA_causal_eq]
  calc ∑ j, π.w j * C_det M (π.a j)
      ≤ ∑ j, π.w j * (K * X + d * (FA_det M (π.a j) - F)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcomp _) (π.w_nonneg j)
    _ = K * X * (∑ j, π.w j) + d * (∑ j, π.w j * FA_det M (π.a j)) -
          d * F * (∑ j, π.w j) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl; intro j _; ring
    _ = K * X + d * (∑ j, π.w j * FA_det M (π.a j) - F) := by rw [π.w_sum]; ring

/-! ## 6. Budjetga mos kesim mavjudligi -/

/-- **Norasmiy da'vo (chekli populyatsiyada kesim, "kvantil + atomda tasodifiylashtirish").**
Chekli indekslar `i` da og'irlik `wt i ≥ 0`, skor `v i ∈ [0,1]`, `v i = 1` da `wt i = 0`
(η = 1 darajasi xarajatsiz). U holda har bir `h > 0` va `B ≥ 0` uchun `0 ≤ c < 1`,
`0 ≤ θ ≤ h` mavjud: `cost(c,θ) = Σ wt·capq c θ h (v)` yoki aynan `B` ga teng, yoki
`c = 0, θ = h` (hamma joyda `h`) va `cost ≤ B` (budjet ortiqcha holi).
Isbot: `G(c) = Σ wt·h·1[v>c]`; `c₀ = min{x ∈ V, x < 1 : G(x) ≤ B}`, `V = {0} ∪ v(ι)`;
`max'` va `min'` orqali `G(c₀) ≤ B ≤ G(c₀) + h·A(c₀)`; `θ` chiziqli tenglamadan.
`B = 0` holi ham shu yerda (`θ`, `c` mos tanlanadi). -/
theorem cut_finite {ι : Type*} [Fintype ι] (wt v : ι → ℝ) (hwt : ∀ i, 0 ≤ wt i)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) (hz : ∀ i, v i = 1 → wt i = 0)
    {h : ℝ} (hh : 0 < h) {B : ℝ} (hB : 0 ≤ B) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ θ ∧ θ ≤ h ∧
      (∑ i, wt i * R004Rate.capq c θ h (v i) = B ∨
        (c = 0 ∧ θ = h ∧ ∑ i, wt i * R004Rate.capq c θ h (v i) ≤ B)) := by
  set G : ℝ → ℝ := fun c => ∑ i, wt i * (if c < v i then h else 0) with hG
  set A : ℝ → ℝ := fun c => ∑ i, wt i * (if v i = c then 1 else 0) with hA
  have hcost : ∀ c θ, ∑ i, wt i * R004Rate.capq c θ h (v i) = G c + θ * A c := by
    intro c θ
    simp only [hG, hA, capq_split, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have hA0 : ∀ c, 0 ≤ A c := fun c =>
    sum_nonneg fun i _ => mul_nonneg (hwt i) (by split_ifs <;> norm_num)
  have hGA : ∀ c, G c + h * A c = ∑ i, wt i * (if c ≤ v i then h else 0) := by
    intro c
    simp only [hG, hA, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases h1 : c < v i
    · simp [h1, h1.le, h1.ne']
    · by_cases h2 : v i = c
      · simp [h2, mul_comm]
      · have h3 : ¬ c ≤ v i := fun hle => h2 (le_antisymm (not_lt.mp h1) hle)
        simp [h1, h2, h3]
  -- budjet ortiqcha holi
  by_cases hsat : G 0 + h * A 0 ≤ B
  · refine ⟨0, h, le_rfl, one_pos, hh.le, le_rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    rw [hcost]; exact hsat
  push Not at hsat
  -- qiymatlar to'plami
  set V : Finset ℝ := (insert 0 (univ.image v)).filter (· < 1) with hV
  have h0V : (0:ℝ) ∈ V := by simp [hV]
  have hVsub : ∀ x ∈ V, 0 ≤ x ∧ x < 1 := by
    intro x hx
    simp only [hV, mem_filter, mem_insert, mem_image, mem_univ, true_and] at hx
    obtain ⟨hx0 | ⟨i, rfl⟩, hx1⟩ := hx
    · exact ⟨hx0 ▸ le_rfl, hx1⟩
    · exact ⟨hv0 i, hx1⟩
  have hmemV : ∀ i, v i < 1 → v i ∈ V := by
    intro i hi
    simp only [hV, mem_filter, mem_insert, mem_image, mem_univ, true_and]
    exact ⟨Or.inr ⟨i, rfl⟩, hi⟩
  set vmax := V.max' ⟨0, h0V⟩ with hvmax
  have hvmaxV : vmax ∈ V := max'_mem _ _
  have hGvmax : G vmax = 0 := by
    simp only [hG]
    apply sum_eq_zero; intro i _
    by_cases hlt : vmax < v i
    · have hv : v i = 1 := by
        by_contra hne
        have hvlt : v i < 1 := lt_of_le_of_ne (hv1 i) hne
        have := V.le_max' (v i) (hmemV i hvlt)
        linarith
      rw [hz i hv, zero_mul]
    · rw [ite_eq_right hlt, mul_zero]
  set S := V.filter (fun x => G x ≤ B) with hS
  have hvmaxS : vmax ∈ S := by
    rw [hS, mem_filter]; exact ⟨hvmaxV, by rw [hGvmax]; exact hB⟩
  set c0 := S.min' ⟨vmax, hvmaxS⟩ with hc0def
  have hc0S : c0 ∈ S := min'_mem _ _
  have hc0V : c0 ∈ V := (mem_filter.1 hc0S).1
  have hGc0 : G c0 ≤ B := (mem_filter.1 hc0S).2
  obtain ⟨hc00, hc01⟩ := hVsub c0 hc0V
  have hup : B ≤ G c0 + h * A c0 := by
    by_contra hlt
    push Not at hlt
    rcases hc00.eq_or_lt with heq | hpos
    · rw [← heq] at hlt; linarith
    · set P := V.filter (· < c0) with hP
      have h0P : (0:ℝ) ∈ P := by rw [hP, mem_filter]; exact ⟨h0V, hpos⟩
      set v' := P.max' ⟨0, h0P⟩ with hv'def
      have hv'P : v' ∈ P := max'_mem _ _
      have hv'V : v' ∈ V := (mem_filter.1 hv'P).1
      have hv'lt : v' < c0 := (mem_filter.1 hv'P).2
      have hGv' : G v' = G c0 + h * A c0 := by
        rw [hGA]
        simp only [hG]
        apply sum_congr rfl; intro i _
        have hiff : v' < v i ↔ c0 ≤ v i := by
          constructor
          · intro hlt'
            by_contra hn
            push Not at hn
            have hmem : v i ∈ P := by
              rw [hP, mem_filter]; exact ⟨hmemV i (lt_trans hn hc01), hn⟩
            have := P.le_max' (v i) hmem
            linarith
          · intro hle; linarith
        by_cases hc : c0 ≤ v i
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
        · rw [ite_eq_right (fun h' => hc (hiff.1 h')), ite_eq_right hc]
      have hv'S : v' ∈ S := by
        rw [hS, mem_filter]; exact ⟨hv'V, by rw [hGv']; exact hlt.le⟩
      have := S.min'_le v' hv'S
      linarith
  by_cases hAz : A c0 = 0
  · refine ⟨c0, 0, hc00, hc01, le_rfl, hh.le, Or.inl ?_⟩
    rw [hcost]
    rw [hAz] at hup
    linarith
  · have hApos : 0 < A c0 := lt_of_le_of_ne (hA0 c0) (Ne.symm hAz)
    refine ⟨c0, (B - G c0) / A c0, hc00, hc01, div_nonneg (by linarith) hApos.le, ?_, Or.inl ?_⟩
    · rw [div_le_iff₀ hApos]; linarith
    · rw [hcost]; field_simp; ring

/-- Kesilgan qoida `q(η) = h·1[η>c] + θ·1[η=c]` xotirasiz monoton qoida sifatida. -/
noncomputable def capMem (c θ h : ℝ) (hθ0 : 0 ≤ θ) (hθh : θ ≤ h) (hh1 : h ≤ 1) : Memoryless where
  φ := R004Rate.capq c θ h
  mono := capq_mono hθ0 hθh
  nonneg := fun _ => R004Rate.capq_nonneg hθ0 (hθ0.trans hθh)
  le_one := fun _ => (R004Rate.capq_le hθh (hθ0.trans hθh)).trans hh1

/-- **Norasmiy da'vo.** Xotirasiz qoidaning kutilgan yolg'on signallari `≥ 0`. -/
theorem FA_mem_nonneg (φ : Memoryless) : 0 ≤ FA_mem M φ := by
  rw [FA_mem_eq]
  exact sum_nonneg fun ω _ => mul_nonneg (M.μ_nonneg ω) (sum_nonneg fun t _ =>
    mul_nonneg (φ.nonneg _) (sub_nonneg.2 (Y_le_one M t ω)))

/-- **Norasmiy da'vo (`exists_cut`, budjetga moslik — isbotlangan, faraz emas).**
Har bir `0 < h ≤ 1` va `B ≥ 0` uchun `0 ≤ c < 1`, `0 ≤ θ ≤ h` va xotirasiz monoton
`φ = capq c θ h` mavjud: yoki `FA_mem φ = B` (budjet aniq to'ldiriladi), yoki
`c = 0`, `θ = h` (hamma qaror vaqtida `h` ehtimol bilan signal) va `FA_mem φ ≤ B`.
Xarajat `FA_mem_tower` (tower) orqali `ν`-o'lchov shaklida hisoblanadi; `η = 1` darajasi
xarajatsiz bo'lgani uchun `c < 1` tanlanadi. Manba: SHARP_RATE.md 1–2-qadam, MODEL.md §2.1. -/
theorem exists_cut {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ θ ∧ θ ≤ h ∧
      ∃ φ : Memoryless, φ.φ = R004Rate.capq c θ h ∧
        (FA_mem M φ = B ∨ (c = 0 ∧ θ = h ∧ FA_mem M φ ≤ B)) := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθh, hcase⟩ := cut_finite (ι := M.Ω × Fin M.N)
    (fun p => M.μ p.1 * (1 - eta M p.2 p.1)) (fun p => eta M p.2 p.1)
    (fun p => mul_nonneg (M.μ_nonneg _) (sub_nonneg.2 (eta_le_one M _ _)))
    (fun p => eta_nonneg M _ _) (fun p => eta_le_one M _ _)
    (fun p hp => by simp only [hp, sub_self, mul_zero]) hh0 hB
  refine ⟨c, θ, hc0, hc1, hθ0, hθh, capMem c θ h hθ0 hθh hh1, rfl, ?_⟩
  have hFA : FA_mem M (capMem c θ h hθ0 hθh hh1) = ∑ p : M.Ω × Fin M.N,
      M.μ p.1 * (1 - eta M p.2 p.1) * R004Rate.capq c θ h (eta M p.2 p.1) := by
    rw [FA_mem_tower, Fintype.sum_prod_type]
    apply sum_congr rfl; intro ω _
    rw [mul_sum]; apply sum_congr rfl; intro t _
    simp only [capMem]; ring
  rw [hFA]; exact hcase

/-- **Norasmiy da'vo (`B = 0` holi).** Nol budjetda ham kesim mavjud: `0 ≤ c < 1`,
`0 ≤ θ ≤ h`, `φ = capq c θ h`, `FA_mem φ = 0`. -/
theorem exists_cut_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ θ ∧ θ ≤ h ∧
      ∃ φ : Memoryless, φ.φ = R004Rate.capq c θ h ∧ FA_mem M φ = 0 := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, hcase⟩ := exists_cut M hh0 hh1 le_rfl
  refine ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, ?_⟩
  have := FA_mem_nonneg M φ
  rcases hcase with h' | ⟨_, _, h'⟩ <;> linarith

/-- **Norasmiy da'vo (budjet ortiqcha holi).** `ν = E Σ_t (1 - Y_t)` (barcha mumkin bo'lgan
yolg'on signal o'rinlari) bo'lsa va `h·ν ≤ B`, u holda `c = 0, θ = h` qoidasi (hamma
joyda `h` ehtimol) budjetga mos: `FA_mem = h·ν ≤ B`; bu qoida har bir `η ≥ 0` da `h`. -/
theorem cut_saturated {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {B : ℝ}
    (hsat : h * (∑ ω, M.μ ω * ∑ t, (1 - Y M t ω)) ≤ B) :
    FA_mem M (capMem 0 h h hh0.le le_rfl hh1) = h * (∑ ω, M.μ ω * ∑ t, (1 - Y M t ω)) ∧
      FA_mem M (capMem 0 h h hh0.le le_rfl hh1) ≤ B ∧
      ∀ t ω, (capMem 0 h h hh0.le le_rfl hh1).φ (eta M t ω) = h := by
  have hall : ∀ t ω, (capMem 0 h h hh0.le le_rfl hh1).φ (eta M t ω) = h := by
    intro t ω
    simp only [capMem, R004Rate.capq]
    have := eta_nonneg M t ω
    by_cases h1 : 0 < eta M t ω
    · rw [ite_eq_left h1]
    · have h2 : eta M t ω = 0 := le_antisymm (not_lt.mp h1) this
      rw [ite_eq_right h1, ite_eq_left h2]
  have hFA : FA_mem M (capMem 0 h h hh0.le le_rfl hh1) =
      h * (∑ ω, M.μ ω * ∑ t, (1 - Y M t ω)) := by
    rw [FA_mem_eq, mul_sum]
    apply sum_congr rfl; intro ω _
    rw [mul_sum, mul_sum, mul_sum]
    apply sum_congr rfl; intro t _
    rw [hall]; ring
  exact ⟨hFA, hFA ▸ hsat, hall⟩

/-- **Norasmiy da'vo (`η = 1` darajasi).** Kesim `c < 1` bo'lgani uchun `η = 1` darajasida
qoida doim `h` ehtimol bilan signal beradi, va bu darajaning kutilgan yolg'on signal massasi
nol: `Σ_ω μ·1[η_t = 1]·(1 - Y_t) = 0` (tower orqali). -/
theorem cut_top_level {c θ h : ℝ} (hc1 : c < 1) (t : Fin M.N) :
    R004Rate.capq c θ h 1 = h ∧
      ∑ ω, M.μ ω * (if eta M t ω = 1 then (1:ℝ) else 0) * (1 - Y M t ω) = 0 := by
  refine ⟨by simp [R004Rate.capq, hc1], ?_⟩
  rw [← towerK_compl M t (fun ω => if eta M t ω = 1 then (1:ℝ) else 0)
    (fun ω ω' hi => by rw [eta_congr M t hi])]
  apply sum_eq_zero; intro ω _
  by_cases he : eta M t ω = 1
  · rw [he]; ring
  · rw [ite_eq_right he]; ring

/-! ## 7. Kesilgan qoida vs har qanday sababiy aralashma -/

/-- **Norasmiy da'vo.** `0 ≤ c < 1`, `F = B` yoki `c = 0`, `F_π ≤ B` bo'lsa,
budjet jarimasi `c/(1-c)·(F_π - F) ≤ 0`. -/
theorem budget_penalty_nonpos {c F B Fπ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcase : F = B ∨ c = 0) (hπ : Fπ ≤ B) : c / (1 - c) * (Fπ - F) ≤ 0 := by
  rcases hcase with h | h
  · subst h
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc0 (by linarith)) (by linarith)
  · subst h; simp

/-- **Norasmiy da'vo (`capped_vs_causal`, SHARP_RATE.md 2–5-qadam).** `InClass m` modelda
har bir `0 < h ≤ 1` va `B ≥ 0` uchun budjetga mos (`FA_mem φ ≤ B`, isbotlangan) kesilgan
xotirasiz qoida `φ = capq c θ h` mavjudki, `FA_π ≤ B` bo'lgan **har qanday** sababiy
aralashma `π` uchun `C_π ≤ (1/h + 1 + m·h)·C_mem φ`.
Isbot: `R004Rate.capped_rate_penalty` ko'prik `toRate` orqali har bir deterministik
komponentga, so'ng `mixture_bound` va `budget_penalty_nonpos`. -/
theorem capped_vs_causal (m : ℕ) (hcl : InClass M m) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ θ ∧ θ ≤ h ∧
      ∃ φ : Memoryless, φ.φ = R004Rate.capq c θ h ∧ FA_mem M φ ≤ B ∧
        ∀ π : CausalPolicy M, FA_causal M π ≤ B →
          C_causal M π ≤ (1 / h + 1 + m * h) * C_mem M φ := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, hcase⟩ := exists_cut M hh0 hh1 hB
  have hFA : FA_mem M φ ≤ B := by rcases hcase with h' | ⟨_, _, h'⟩ <;> linarith
  refine ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, hFA, fun π hπ => ?_⟩
  have hcomp : ∀ a : DetPolicy M, C_det M a ≤ (1 / h + 1 + m * h) * C_mem M φ +
      c / (1 - c) * (FA_det M a - FA_mem M φ) := by
    intro a
    have := R004Rate.capped_rate_penalty (M := toRate M) M.μ_nonneg (toRate_disj M) m
      (fun ω _ => hcl ω) hc0 hc1 hθ0 hθh hh0 hh1 a
    rwa [C_opt_bridge, FA_opt_bridge, C_alg_bridge M φ hφ, FA_alg_bridge M φ hφ] at this
  have hmix := mixture_bound M π _ _ _ _ hcomp
  have hpen := budget_penalty_nonpos (F := FA_mem M φ) hc0 hc1
    (by rcases hcase with h' | ⟨h', _, _⟩
        · exact Or.inl h'
        · exact Or.inr h') hπ
  linarith

/-- **Norasmiy da'vo (`threshold_vs_causal`, `h = 1`, Neyman–Pearson).** `InClass m`
modelda har bir `B ≥ 0` uchun budjetga mos ostona qoida `φ = capq c θ 1` mavjudki,
`FA_π ≤ B` bo'lgan har qanday sababiy aralashma `π` uchun `C_π ≤ m·C_mem φ`.
Isbot: `np_rate_penalty` ko'prik orqali, `mixture_bound`, `budget_penalty_nonpos`. -/
theorem threshold_vs_causal (m : ℕ) (hcl : InClass M m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      ∃ φ : Memoryless, φ.φ = R004Rate.capq c θ 1 ∧ FA_mem M φ ≤ B ∧
        ∀ π : CausalPolicy M, FA_causal M π ≤ B → C_causal M π ≤ m * C_mem M φ := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, hcase⟩ := exists_cut M one_pos le_rfl hB
  have hFA : FA_mem M φ ≤ B := by rcases hcase with h' | ⟨_, _, h'⟩ <;> linarith
  refine ⟨c, θ, hc0, hc1, hθ0, hθh, φ, hφ, hFA, fun π hπ => ?_⟩
  have hcomp : ∀ a : DetPolicy M, C_det M a ≤ m * C_mem M φ +
      c / (1 - c) * (FA_det M a - FA_mem M φ) := by
    intro a
    have := np_rate_penalty (R := toRate M) M.μ_nonneg (toRate_disj M) m
      (fun ω _ => hcl ω) hc1 hθ0 hθh a
    rwa [C_opt_bridge, FA_opt_bridge, C_alg_bridge M φ hφ, FA_alg_bridge M φ hφ] at this
  have hmix := mixture_bound M π _ _ _ _ hcomp
  have hpen := budget_penalty_nonpos (F := FA_mem M φ) hc0 hc1
    (by rcases hcase with h' | ⟨h', _, _⟩
        · exact Or.inl h'
        · exact Or.inr h') hπ
  linarith

/-! ## 8. `OPT` va `bestMem` ning `sSup` xossalari -/

/-- Nol sababiy siyosat: hech qachon signal bermaydi. -/
noncomputable def zeroPolicy : CausalPolicy M where
  k := 1
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by simp
  a := fun _ _ _ => false

/-- Nol xotirasiz qoida `φ ≡ 0`. -/
noncomputable def zeroMem : Memoryless where
  φ := fun _ => 0
  mono := monotone_const
  nonneg := fun _ => le_rfl
  le_one := fun _ => zero_le_one

/-- **Norasmiy da'vo.** Nol siyosatning xarajati va qamrovi nol. -/
theorem zeroPolicy_FA_C : FA_causal M (zeroPolicy M) = 0 ∧ C_causal M (zeroPolicy M) = 0 := by
  constructor
  · simp [FA_causal, zeroPolicy, falseCount, detAlarm]
  · simp [C_causal, zeroPolicy, covered, detAlarm]

/-- **Norasmiy da'vo.** Nol xotirasiz qoidaning xarajati va qamrovi nol. -/
theorem zeroMem_FA_C : FA_mem M zeroMem = 0 ∧ C_mem M zeroMem = 0 := by
  constructor
  · rw [FA_mem_eq]; simp [zeroMem]
  · rw [C_mem_eq]; simp [zeroMem]

/-- **Norasmiy da'vo.** Deterministik sababiy siyosat qamrovi `[0,1]` da. -/
theorem C_det_mem (a : DetPolicy M) : 0 ≤ C_det M a ∧ C_det M a ≤ 1 := by
  have h01 : ∀ ω, 0 ≤ covered M (detAlarm M a ω) ω ∧ covered M (detAlarm M a ω) ω ≤ 1 := by
    intro ω; unfold covered; split_ifs <;> norm_num
  constructor
  · exact sum_nonneg fun ω _ => mul_nonneg (M.μ_nonneg ω) (h01 ω).1
  · calc C_det M a ≤ ∑ ω, M.μ ω * 1 :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h01 ω).2 (M.μ_nonneg ω)
      _ = 1 := by simp [M.μ_sum]

/-- **Norasmiy da'vo.** Har qanday sababiy aralashma qamrovi `[0,1]` da. -/
theorem C_causal_mem (π : CausalPolicy M) : 0 ≤ C_causal M π ∧ C_causal M π ≤ 1 := by
  rw [C_causal_eq]
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (π.w_nonneg j) (C_det_mem M _).1
  · calc ∑ j, π.w j * C_det M (π.a j) ≤ ∑ j, π.w j * 1 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (C_det_mem M _).2 (π.w_nonneg j)
      _ = 1 := by simp [π.w_sum]

/-- **Norasmiy da'vo.** Har qanday xotirasiz qoida qamrovi `[0,1]` da (`C_mem_eq` dan). -/
theorem C_mem_mem (φ : Memoryless) : 0 ≤ C_mem M φ ∧ C_mem M φ ≤ 1 := by
  rw [C_mem_eq]
  have hp : ∀ ω, 0 ≤ ∏ t ∈ winSet M ω, (1 - φ.φ (eta M t ω)) ∧
      ∏ t ∈ winSet M ω, (1 - φ.φ (eta M t ω)) ≤ 1 := fun ω =>
    ⟨prod_nonneg fun t _ => sub_nonneg.2 (φ.le_one _),
     prod_le_one₀ (fun t _ => sub_nonneg.2 (φ.le_one _))
       (fun t _ => by linarith [φ.nonneg (eta M t ω)])⟩
  constructor
  · exact sum_nonneg fun ω _ => mul_nonneg (M.μ_nonneg ω) (by linarith [(hp ω).2])
  · calc ∑ ω, M.μ ω * (1 - ∏ t ∈ winSet M ω, (1 - φ.φ (eta M t ω))) ≤ ∑ ω, M.μ ω * 1 :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by linarith [(hp ω).1])
            (M.μ_nonneg ω)
      _ = 1 := by simp [M.μ_sum]

/-- **Norasmiy da'vo.** `B ≥ 0` da `OPT` to'plami bo'sh emas (nol siyosat). -/
theorem OPT_set_nonempty {B : ℝ} (hB : 0 ≤ B) :
    {c | ∃ π : CausalPolicy M, FA_causal M π ≤ B ∧ c = C_causal M π}.Nonempty :=
  ⟨0, zeroPolicy M, by rw [(zeroPolicy_FA_C M).1]; exact hB, (zeroPolicy_FA_C M).2.symm⟩

/-- **Norasmiy da'vo.** `OPT` to'plami yuqoridan `1` bilan chegaralangan. -/
theorem OPT_set_bdd (B : ℝ) :
    BddAbove {c | ∃ π : CausalPolicy M, FA_causal M π ≤ B ∧ c = C_causal M π} :=
  ⟨1, by rintro x ⟨π, -, rfl⟩; exact (C_causal_mem M π).2⟩

/-- **Norasmiy da'vo.** `B ≥ 0` da `bestMem` to'plami bo'sh emas (`φ ≡ 0`). -/
theorem bestMem_set_nonempty {B : ℝ} (hB : 0 ≤ B) :
    {c | ∃ φ : Memoryless, FA_mem M φ ≤ B ∧ c = C_mem M φ}.Nonempty :=
  ⟨0, zeroMem, by rw [(zeroMem_FA_C M).1]; exact hB, (zeroMem_FA_C M).2.symm⟩

/-- **Norasmiy da'vo.** `bestMem` to'plami yuqoridan `1` bilan chegaralangan. -/
theorem bestMem_set_bdd (B : ℝ) :
    BddAbove {c | ∃ φ : Memoryless, FA_mem M φ ≤ B ∧ c = C_mem M φ} :=
  ⟨1, by rintro x ⟨φ, -, rfl⟩; exact (C_mem_mem M φ).2⟩

/-- **Norasmiy da'vo.** Budjetga mos har bir sababiy siyosat qamrovi `≤ OPT`. -/
theorem le_OPT {B : ℝ} (π : CausalPolicy M) (hπ : FA_causal M π ≤ B) : C_causal M π ≤ OPT M B :=
  le_csSup (OPT_set_bdd M B) ⟨π, hπ, rfl⟩

/-- **Norasmiy da'vo.** Budjetga mos har bir xotirasiz qoida qamrovi `≤ bestMem`. -/
theorem le_bestMem {B : ℝ} (φ : Memoryless) (hφ : FA_mem M φ ≤ B) : C_mem M φ ≤ bestMem M B :=
  le_csSup (bestMem_set_bdd M B) ⟨φ, hφ, rfl⟩

/-- **Norasmiy da'vo.** `B ≥ 0` da `0 ≤ OPT ≤ 1`. -/
theorem OPT_mem {B : ℝ} (hB : 0 ≤ B) : 0 ≤ OPT M B ∧ OPT M B ≤ 1 :=
  ⟨(zeroPolicy_FA_C M).2 ▸ le_OPT M (zeroPolicy M) (by rw [(zeroPolicy_FA_C M).1]; exact hB),
   csSup_le (OPT_set_nonempty M hB) (by rintro x ⟨π, -, rfl⟩; exact (C_causal_mem M π).2)⟩

/-- **Norasmiy da'vo.** `B ≥ 0` da `0 ≤ bestMem ≤ 1`. -/
theorem bestMem_mem {B : ℝ} (hB : 0 ≤ B) : 0 ≤ bestMem M B ∧ bestMem M B ≤ 1 :=
  ⟨(zeroMem_FA_C M).2 ▸ le_bestMem M zeroMem (by rw [(zeroMem_FA_C M).1]; exact hB),
   csSup_le (bestMem_set_nonempty M hB) (by rintro x ⟨φ, -, rfl⟩; exact (C_mem_mem M φ).2)⟩

/-- **Norasmiy da'vo.** Budjetga mos `φ` budjetga mos har bir sababiy `π` ni `K` marta
qoplasa (`C_π ≤ K·C_φ`), u holda `OPT ≤ K·bestMem`. Farazlar: `K ≥ 0`, `B ≥ 0`. -/
theorem OPT_le_of_dominating {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (φ : Memoryless)
    (hφ : FA_mem M φ ≤ B)
    (hdom : ∀ π : CausalPolicy M, FA_causal M π ≤ B → C_causal M π ≤ K * C_mem M φ) :
    OPT M B ≤ K * bestMem M B := by
  apply csSup_le (OPT_set_nonempty M hB)
  rintro x ⟨π, hπ, rfl⟩
  exact (hdom π hπ).trans (mul_le_mul_of_nonneg_left (le_bestMem M φ hφ) hK)

/-! ## 9. Ko'paytuvchini optimallashtirish va yakuniy quyi chegara -/

/-- **Norasmiy da'vo (`factor_min`).** Har bir `h > 0` uchun `1 + 2√m ≤ 1/h + 1 + m·h`
(AM–GM: `1/h + m h - 2√m = (1 - √m·h)²/h ≥ 0`). -/
theorem factor_min (m : ℕ) {h : ℝ} (hh : 0 < h) :
    1 + 2 * Real.sqrt m ≤ 1 / h + 1 + m * h := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have hmh : (m : ℝ) * h = Real.sqrt m ^ 2 * h := by rw [hs]
  calc 1 + 2 * Real.sqrt m ≤ 1 + 2 * Real.sqrt m + (1 - Real.sqrt m * h) ^ 2 / h :=
        le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hh.le)
    _ = 1 / h + 1 + m * h := by rw [hmh]; field_simp; ring

/-- **Norasmiy da'vo (`factor_min` tenglik holi).** `m > 0` da `h = 1/√m` uchun
`1/h + 1 + m·h = 1 + 2√m`, ya'ni bu tanlov `factor_min` bahosida optimal. -/
theorem factor_min_eq (m : ℕ) (hm : 0 < m) :
    1 / (1 / Real.sqrt m) + 1 + m * (1 / Real.sqrt m) = 1 + 2 * Real.sqrt m := by
  have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [one_div_one_div, mul_one_div, Real.div_sqrt]
  ring

/-- **Norasmiy da'vo.** `InClass m`, `B ≥ 0`, `0 < h ≤ 1` bo'lsa,
`OPT(M,B) ≤ (1/h + 1 + m·h)·bestMem(M,B)`. -/
theorem OPT_le_capped (m : ℕ) (hcl : InClass M m) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) : OPT M B ≤ (1 / h + 1 + m * h) * bestMem M B := by
  obtain ⟨_, _, _, _, _, _, φ, _, hφ, hdom⟩ := capped_vs_causal M m hcl hh0 hh1 hB
  exact OPT_le_of_dominating M hB (by positivity) φ hφ hdom

/-- **Norasmiy da'vo.** `m ≥ 1`, `InClass m`, `B ≥ 0` bo'lsa,
`OPT(M,B) ≤ (1 + 2√m)·bestMem(M,B)` (`h = 1/√m`). -/
theorem OPT_le_sqrt (m : ℕ) (hm : 1 ≤ m) (hcl : InClass M m) {B : ℝ} (hB : 0 ≤ B) :
    OPT M B ≤ (1 + 2 * Real.sqrt m) * bestMem M B := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hr1 : 1 ≤ Real.sqrt (m:ℝ) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hm1
  have h := OPT_le_capped M m hcl (one_div_pos.mpr hr) ((div_le_one hr).2 hr1) hB
  rwa [factor_min_eq m (by omega)] at h

/-- **Norasmiy da'vo.** `InClass m`, `B ≥ 0` bo'lsa, `OPT(M,B) ≤ m·bestMem(M,B)`
(Neyman–Pearson, `h = 1`). -/
theorem OPT_le_m (m : ℕ) (hcl : InClass M m) {B : ℝ} (hB : 0 ≤ B) :
    OPT M B ≤ m * bestMem M B := by
  obtain ⟨_, _, _, _, _, _, φ, _, hφ, hdom⟩ := threshold_vs_causal M m hcl hB
  exact OPT_le_of_dominating M hB (by positivity) φ hφ hdom

/-- **Asosiy teorema (R004-K01 quyi chegarasi, `ratio_lower`).**

Norasmiy da'vo: chekli diskret ehtimollik fazosi va diskret vaqtdagi har bir `AlertModel` `M`
uchun, agar har `ω` da onsetni qamray oladigan qaror vaqtlari soni `≤ m` (`InClass M m`,
`m ≥ 1`), budjet `B ≥ 0` va `OPT(M,B) > 0` bo'lsa, eng yaxshi budjetga mos xotirasiz
monoton tasodifiy qoida tarixni ko'ruvchi optimal sababiy siyosatga nisbatan
`bestMem(M,B)/OPT(M,B) ≥ max(1/m, 1/(1+2√m))`.

Farazlar faqat ko'rsatilganlar. Budjetga moslik, kesim `(c, θ)` mavjudligi, kutilgan xarajat
va qamrov formulalari — hammasi yuqorida isbotlangan (`exists_cut`, `FA_mem_eq`,
`C_mem_eq`). Manba: MODEL.md §2.1, SHARP_RATE.md. Zaiflik: model chekli va diskret vaqtli;
budjet kutilgan qiymat bo'yicha (har yo'l uchun kvota emas); bostirish yo'q. -/
theorem ratio_lower (M : AlertModel) (m : ℕ) (hm : 1 ≤ m) (hcl : InClass M m) (B : ℝ)
    (hB : 0 ≤ B) (hopt : 0 < OPT M B) :
    max (1 / (m:ℝ)) (1 / (1 + 2 * Real.sqrt m)) ≤ bestMem M B / OPT M B := by
  have hm1 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 < 1 + 2 * Real.sqrt (m:ℝ) := by positivity
  have h1 := OPT_le_m M m hcl hB
  have h2 := OPT_le_sqrt M m hm hcl hB
  apply max_le
  · rw [div_le_div_iff₀ hm1 hopt]; linarith
  · rw [div_le_div_iff₀ hs hopt]; linarith

/-- **Norasmiy da'vo.** `ratioSet m` ning har bir elementi (`m ≥ 1`) `max(1/m, 1/(1+2√m))`
dan kichik emas. Bu `cstar m` quyi chegarasi uchun `le_csInf` ning nuqtaviy qismi;
`ratioSet m` bo'sh emasligi (yuqori chegara konstruksiyasi) bu faylda isbotlanmaydi. -/
theorem ratioSet_lower (m : ℕ) (hm : 1 ≤ m) :
    ∀ r ∈ ratioSet m, max (1 / (m:ℝ)) (1 / (1 + 2 * Real.sqrt m)) ≤ r := by
  rintro r ⟨M, B, hB, hcl, hopt, rfl⟩
  exact ratio_lower M m hm hcl B hB hopt

end R004K01
end CyberLean
