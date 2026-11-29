import Mathlib

/-!
# ROUND-004: kesilgan (capped) monoton signal qoidasi uchun `1/(1+2√m)` quyi chegarasi

Manba: `research/rounds/R004/PROBLEM.md` §2–3 (R003-Q2 davomi), R003 yuqori chegarasi:
`research/rounds/R003/alert_evaluation_audit.md` T-A.

**Model (chekli, ekzogen, cooldown yo'q).** `Ω` chekli stsenariylar to'plami, `μ ≥ 0` vaznlar
(normallash shart emas). `W` chekli qaror oynalari, `E` chekli hodisalar. `elig ω e ⊆ W` —
`ω` da `e` hodisaga kredit bera oladigan oynalar (ekzogen: signal ularni o'zgartirmaydi).
Har oynada `info w : Ω → I` — shu oynagacha mavjud axborot. `hit w ω = 1`, agar `w` biror
hodisaga kredit bersa. Skor — aniq posterior `η_w = P(hit_w = 1 | info_w)` (`post`).

* OPT — ixtiyoriy deterministik moslashgan siyosat `a w : I → Bool` (tarixni ko'radi).
  Tasodifiy OPT tangalarini `Ω` ga qo'shish orqali qamraladi (shunda `info` ham ularni ko'radi).
* ALG — `q(η) = h` (`η > c`), `θ` (`η = c`), `0` (`η < c`), `0 ≤ θ ≤ h ≤ 1`; har oynada
  stsenariydan mustaqil Bernoulli tangalari (mahsulot qonuni `coinW`).
* Kredit: hodisa kamida bitta signal uning `elig` oynasiga tushsa, 1 kredit.
* Yolg'on signal (FA): `hit = 0` oynadagi signal.

**Asosiy natija** (`capped_rate`, `capped_rate_sqrt`):
`E C_opt ≤ (1/h + 1 + m h) · E C_alg`, `h = 1/√m` da `E C_opt ≤ (1 + 2√m) · E C_alg`.

**Formallashtirilmagan / premissa sifatida olingan qismlar** (docstringlarda ham):
1. Hodisalar `elig` to'plamlari har `ω` da o'zaro kesishmaydi (har oynada ko'pi bilan bitta
   hodisa) — `hdisj` premissasi.
2. Budjet mosligi `FA_opt ≤ FA_alg` yoki `c = 0` (budjet tugamagan holat) — premissa;
   chekli saralangan xarajatlar uchun `R004Cut.prefix_and_tie` kesimni quradi.
3. Uzluksiz vaqt, `L`, `H`, `D`, `m_eff = ⌈(H-L)/D⌉` bilan aloqasi formallashtirilmagan: `m` bu
   yerda shunchaki `|elig ω e| ≤ m` chegarasi.
4. R003 ning ikki turli misoli alohida `CyberLean.R004Upper` modulida berilgan.

Lean faqat yozilgan teoremalarni yozilgan farazlar ostida tekshiradi; yangilik va real
tarmoqdagi bashorat sifati tekshirilmaydi.
-/

namespace CyberLean
namespace R004Rate

open Finset

/-! ## 1. Mustaqil urinishlar: `1 - ∏(1-pᵢ) ≥ S/(1+S)` -/

/-- **Norasmiy da'vo.** `0 ≤ pᵢ ≤ 1` bo'lsa, `∏ᵢ(1-pᵢ) ≤ 1/(1 + ∑ᵢ pᵢ)`.
Isbot: `Finset` bo'yicha induksiya, qadam `(1-p)(1+S+p) ≤ 1+S`.
Manba: R004 capped-monoton argumenti, "hodisa ichida mahsulot" qadami. -/
theorem prod_one_sub_le_inv {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ 1 / (1 + ∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hpa0 := h0 a (mem_insert_self a s)
    have hpa1 := h1 a (mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have step : (1 - p a) * (1 / (1 + ∑ i ∈ s, p i)) ≤ 1 / (1 + (p a + ∑ i ∈ s, p i)) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc (1 - p a) * ∏ i ∈ s, (1 - p i) ≤ (1 - p a) * (1 / (1 + ∑ i ∈ s, p i)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ _ := step

/-- **Norasmiy da'vo.** Mustaqil urinishlarda kamida bitta muvaffaqiyat ehtimoli
`1 - ∏(1-pᵢ) ≥ S/(1+S)`, `S = ∑ pᵢ`, `0 ≤ pᵢ ≤ 1`. Manba: R004 argumenti. -/
theorem one_sub_prod_ge {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, p i) / (1 + ∑ i ∈ s, p i) ≤ 1 - ∏ i ∈ s, (1 - p i) := by
  have hS : 0 ≤ ∑ i ∈ s, p i := sum_nonneg h0
  have key := prod_one_sub_le_inv s p h0 h1
  have : (∑ i ∈ s, p i) / (1 + ∑ i ∈ s, p i) = 1 - 1 / (1 + ∑ i ∈ s, p i) := by
    field_simp
    ring
  linarith

/-- **Norasmiy da'vo.** Ko'pi bilan `m` ta urinish, har biri `≤ h` ehtimolli bo'lsa,
`P(hit) ≥ S/(1 + m h)`. Farazlar: `0 ≤ h`, `0 ≤ pᵢ ≤ min(1,h)`, `|s| ≤ m`. Manba: R004. -/
theorem one_sub_prod_ge_capped {ι : Type*} (s : Finset ι) (p : ι → ℝ) (m : ℕ) (h : ℝ)
    (hh0 : 0 ≤ h) (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) (hh : ∀ i ∈ s, p i ≤ h)
    (hcard : s.card ≤ m) :
    (∑ i ∈ s, p i) / (1 + m * h) ≤ 1 - ∏ i ∈ s, (1 - p i) := by
  have hS : 0 ≤ ∑ i ∈ s, p i := sum_nonneg h0
  have hSle : ∑ i ∈ s, p i ≤ m * h := by
    calc ∑ i ∈ s, p i ≤ ∑ _i ∈ s, h := sum_le_sum hh
      _ = s.card * h := by simp
      _ ≤ m * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hh0
  calc (∑ i ∈ s, p i) / (1 + m * h) ≤ (∑ i ∈ s, p i) / (1 + ∑ i ∈ s, p i) :=
        div_le_div_of_nonneg_left hS (by linarith) (by linarith)
    _ ≤ _ := one_sub_prod_ge s p h0 h1

/-- **Norasmiy da'vo.** Bitta urinish `j ∈ s` ning o'zi `P(hit) ≥ p_j` ni beradi. -/
theorem one_sub_prod_ge_single {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) {j : ι} (hj : j ∈ s) :
    p j ≤ 1 - ∏ i ∈ s, (1 - p i) := by
  rw [← mul_prod_erase s _ hj]
  have hle : ∏ i ∈ s.erase j, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i hi => by linarith [h1 i (mem_of_mem_erase hi)])
      (fun i hi => by linarith [h0 i (mem_of_mem_erase hi)])
  have hge : 0 ≤ ∏ i ∈ s.erase j, (1 - p i) :=
    prod_nonneg (fun i hi => by linarith [h1 i (mem_of_mem_erase hi)])
  have := h1 j hj
  nlinarith

/-! ## 2. Mustaqil tangalarning mahsulot qonuni -/

section Coins

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Mustaqil Bernoulli(`q w`) tangalarining `W → Bool` dagi mahsulot qonuni. -/
def coinW (q : W → ℝ) (b : W → Bool) : ℝ := ∏ w, if b w then q w else 1 - q w

lemma sum_prod_bool (g : W → Bool → ℝ) :
    ∑ b : W → Bool, ∏ w, g w (b w) = ∏ w, (g w true + g w false) := by
  have := sum_prod_piFinset (ι := W) (Finset.univ : Finset Bool) g
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp

/-- Mahsulot qonuni ehtimollik taqsimoti: umumiy massa 1. -/
theorem coinW_total (q : W → ℝ) : ∑ b, coinW q b = 1 := by
  unfold coinW
  rw [sum_prod_bool (fun w x => if x then q w else 1 - q w)]
  simp

/-- **Norasmiy da'vo (mustaqillik).** `s` dagi hech bir tanga tushmaslik ehtimoli
`∏_{w∈s}(1 - q w)`. Bu mahsulot qonunidan hisoblanadi, premissa emas. -/
theorem coinW_noHit (q : W → ℝ) (s : Finset W) :
    ∑ b, coinW q b * (if ∀ w ∈ s, b w = false then 1 else 0) = ∏ w ∈ s, (1 - q w) := by
  have hind : ∀ b : W → Bool, (if ∀ w ∈ s, b w = false then (1 : ℝ) else 0)
      = ∏ w, (if w ∈ s ∧ b w = true then (0 : ℝ) else 1) := by
    intro b
    split_ifs with hb
    · symm; apply prod_eq_one
      intro w _
      by_cases hw : w ∈ s
      · simp [hw, hb w hw]
      · simp [hw]
    · simp only [not_forall, Bool.not_eq_false] at hb
      obtain ⟨w, hw, hbw⟩ := hb
      symm; apply prod_eq_zero (mem_univ w)
      simp [hw, hbw]
  have : ∀ b : W → Bool, coinW q b * (if ∀ w ∈ s, b w = false then (1 : ℝ) else 0)
      = ∏ w, (fun w x => (if x then q w else 1 - q w) *
          (if w ∈ s ∧ x = true then (0 : ℝ) else 1)) w (b w) := by
    intro b
    rw [hind, coinW, ← prod_mul_distrib]
  rw [sum_congr rfl (fun b _ => this b)]
  refine (sum_prod_bool (fun w x => (if x then q w else 1 - q w) *
      (if w ∈ s ∧ x = true then (0 : ℝ) else 1))).trans ?_
  rw [show ∏ w ∈ s, (1 - q w) = ∏ w, (if w ∈ s then 1 - q w else 1) by
    rw [prod_ite_mem, univ_inter]]
  apply prod_congr rfl
  intro w _
  by_cases hw : w ∈ s <;> simp [hw]

/-- **Norasmiy da'vo.** `s` dagi kamida bitta tanga tushish ehtimoli `1 - ∏_{w∈s}(1 - q w)`. -/
theorem coinW_hit (q : W → ℝ) (s : Finset W) :
    ∑ b, coinW q b * (if ∃ w ∈ s, b w = true then 1 else 0) = 1 - ∏ w ∈ s, (1 - q w) := by
  have hpt : ∀ b : W → Bool, coinW q b * (if ∃ w ∈ s, b w = true then (1 : ℝ) else 0)
      = coinW q b - coinW q b * (if ∀ w ∈ s, b w = false then (1 : ℝ) else 0) := by
    intro b
    by_cases h : ∃ w ∈ s, b w = true
    · have h' : ¬ ∀ w ∈ s, b w = false := by
        obtain ⟨w, hw, hbw⟩ := h
        intro hall; simp [hall w hw] at hbw
      simp [h, h']
    · have h' : ∀ w ∈ s, b w = false := by
        intro w hw
        by_contra hc
        exact h ⟨w, hw, by simpa using hc⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
      ring
  rw [sum_congr rfl (fun b _ => hpt b), sum_sub_distrib, coinW_total, coinW_noHit]

end Coins

/-! ## 3. Chekli model, aniq posterior va "tower" tengligi -/

section Model

open Classical

/-- Chekli ekzogen model: `μ` stsenariy vaznlari, `elig ω e` — `ω` da `e` hodisaga kredit
bera oladigan oynalar, `info w` — `w` oynagacha mavjud axborot. -/
structure Model (Ω W E I : Type*) where
  μ : Ω → ℝ
  elig : Ω → E → Finset W
  info : W → Ω → I

variable {Ω W E I : Type*} [Fintype Ω] [Fintype W] [Fintype E] (M : Model Ω W E I)

/-- `w` oynadagi signal biror hodisaga kredit beradimi (`1`) yoki yo'q (`0`). -/
noncomputable def hit (w : W) (ω : Ω) : ℝ := if ∃ e, w ∈ M.elig ω e then 1 else 0

/-- `info w` tolasining massasi. -/
noncomputable def mass (w : W) (ω : Ω) : ℝ :=
  ∑ x, if M.info w x = M.info w ω then M.μ x else 0

/-- `info w` tolasidagi `hit` massasi. -/
noncomputable def hitMass (w : W) (ω : Ω) : ℝ :=
  ∑ x, if M.info w x = M.info w ω then M.μ x * hit M w x else 0

/-- Aniq posterior skor `η_w(ω) = P(hit_w = 1 | info_w)` (massa nol bo'lsa `0`). -/
noncomputable def post (w : W) (ω : Ω) : ℝ := hitMass M w ω / mass M w ω

lemma hit_nonneg (w : W) (ω : Ω) : 0 ≤ hit M w ω := by unfold hit; split_ifs <;> norm_num

lemma hit_le_one (w : W) (ω : Ω) : hit M w ω ≤ 1 := by unfold hit; split_ifs <;> norm_num

lemma post_congr (w : W) {ω ω' : Ω} (h : M.info w ω = M.info w ω') :
    post M w ω = post M w ω' := by
  unfold post hitMass mass; rw [h]

lemma mass_congr (w : W) {ω ω' : Ω} (h : M.info w ω = M.info w ω') :
    mass M w ω = mass M w ω' := by
  unfold mass; rw [h]

variable {M}

lemma le_mass (hμ : ∀ ω, 0 ≤ M.μ ω) (w : W) (ω : Ω) : M.μ ω ≤ mass M w ω := by
  unfold mass
  have := single_le_sum (s := univ) (f := fun x => if M.info w x = M.info w ω then M.μ x else 0)
    (fun x _ => by split_ifs <;> simp [hμ x]) (mem_univ ω)
  simpa using this

lemma post_nonneg (hμ : ∀ ω, 0 ≤ M.μ ω) (w : W) (ω : Ω) : 0 ≤ post M w ω := by
  unfold post hitMass mass
  apply div_nonneg <;> apply sum_nonneg <;> intro x _ <;> split_ifs <;>
    simp [hμ x, mul_nonneg (hμ x) (hit_nonneg M w x)]

lemma post_le_one (hμ : ∀ ω, 0 ≤ M.μ ω) (w : W) (ω : Ω) : post M w ω ≤ 1 := by
  unfold post
  have hle : hitMass M w ω ≤ mass M w ω := by
    unfold hitMass mass
    apply sum_le_sum; intro x _
    split_ifs
    · nlinarith [hμ x, hit_le_one M w x]
    · exact le_rfl
  have hm0 : 0 ≤ mass M w ω := (hμ ω).trans (le_mass hμ w ω)
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact (div_le_one hpos).2 hle

/-- **Norasmiy da'vo (aniq posterior, tower xossasi).** `info_w` ning har qanday funksiyasi `G`
uchun `E[G · η_w] = E[G · hit_w]`. Farazlar: `μ ≥ 0`, `G` `info w` bo'yicha o'lchovli.
Bu "exact posterior" premissasining o'zi emas — `post` ta'rifidan isbotlanadi. -/
theorem tower (hμ : ∀ ω, 0 ≤ M.μ ω) (w : W) (G : Ω → ℝ)
    (hG : ∀ ω ω', M.info w ω = M.info w ω' → G ω = G ω') :
    ∑ ω, M.μ ω * G ω * post M w ω = ∑ ω, M.μ ω * G ω * hit M w ω := by
  calc ∑ ω, M.μ ω * G ω * post M w ω
      = ∑ ω, ∑ x, (if M.info w x = M.info w ω then
          (M.μ ω * G ω / mass M w ω) * (M.μ x * hit M w x) else 0) := by
        apply sum_congr rfl; intro ω _
        unfold post hitMass
        rw [show M.μ ω * G ω * ((∑ x, if M.info w x = M.info w ω then M.μ x * hit M w x else 0)
            / mass M w ω) = (M.μ ω * G ω / mass M w ω) *
            (∑ x, if M.info w x = M.info w ω then M.μ x * hit M w x else 0) by ring, mul_sum]
        apply sum_congr rfl; intro x _
        split_ifs <;> simp
    _ = ∑ x, ∑ ω, (if M.info w x = M.info w ω then
          (M.μ ω * G ω / mass M w ω) * (M.μ x * hit M w x) else 0) := sum_comm
    _ = ∑ x, mass M w x * (M.μ x * G x * hit M w x / mass M w x) := by
        apply sum_congr rfl; intro x _
        have hpt : ∀ ω, (if M.info w x = M.info w ω then
            (M.μ ω * G ω / mass M w ω) * (M.μ x * hit M w x) else 0) =
            (if M.info w ω = M.info w x then M.μ ω else 0) *
              (M.μ x * G x * hit M w x / mass M w x) := by
          intro ω
          by_cases h : M.info w x = M.info w ω
          · rw [if_pos h, if_pos h.symm, hG ω x h.symm, mass_congr M w h.symm]; ring
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring
        rw [sum_congr rfl (fun ω _ => hpt ω), ← sum_mul]
        rfl
    _ = ∑ x, M.μ x * G x * hit M w x := by
        apply sum_congr rfl; intro x _
        by_cases hm : mass M w x = 0
        · have : M.μ x = 0 := le_antisymm (hm ▸ le_mass hμ w x) (hμ x)
          simp [hm, this]
        · field_simp

/-- Tower xossasining to'ldiruvchi shakli: `E[G(1-η_w)] = E[G(1-hit_w)]`. -/
theorem tower_compl (hμ : ∀ ω, 0 ≤ M.μ ω) (w : W) (G : Ω → ℝ)
    (hG : ∀ ω ω', M.info w ω = M.info w ω' → G ω = G ω') :
    ∑ ω, M.μ ω * G ω * (1 - post M w ω) = ∑ ω, M.μ ω * G ω * (1 - hit M w ω) := by
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [tower hμ w G hG]

lemma sum_mu_sum_comm (F : W → Ω → ℝ) :
    ∑ ω, M.μ ω * ∑ w, F w ω = ∑ w, ∑ ω, M.μ ω * F w ω := by
  simp_rw [mul_sum]; exact sum_comm

variable (M)

/-! ### Siyosatlar -/

/-- Kesilgan monoton qoida: `η > c` da `h`, `η = c` da `θ`, `η < c` da `0`. -/
noncomputable def capq (c θ h x : ℝ) : ℝ := if c < x then h else if x = c then θ else 0

/-- ALG ning `w` oynadagi signal ehtimoli (faqat joriy posteriorga bog'liq). -/
noncomputable def qv (c θ h : ℝ) (w : W) (ω : Ω) : ℝ := capq c θ h (post M w ω)

/-- OPT ning signal indikatori: moslashgan deterministik `a w : I → Bool`. -/
noncomputable def optAlarm (a : W → I → Bool) (w : W) (ω : Ω) : ℝ :=
  if a w (M.info w ω) = true then 1 else 0

/-- OPT ning kutilgan kreditlari (har hodisaga ko'pi bilan bitta). -/
noncomputable def C_opt (a : W → I → Bool) : ℝ :=
  ∑ ω, M.μ ω * ((univ.filter fun e => ∃ w ∈ M.elig ω e, a w (M.info w ω) = true).card : ℝ)

/-- OPT ning kutilgan yolg'on signallari. -/
noncomputable def FA_opt (a : W → I → Bool) : ℝ :=
  ∑ ω, M.μ ω * ∑ w, optAlarm M a w ω * (1 - hit M w ω)

/-- ALG ning kutilgan kreditlari: har `ω` da mustaqil tangalar `coinW (qv · ω)`. -/
noncomputable def C_alg (c θ h : ℝ) : ℝ :=
  ∑ ω, M.μ ω * ∑ b : W → Bool, coinW (fun w => qv M c θ h w ω) b *
    ((univ.filter fun e => ∃ w ∈ M.elig ω e, b w = true).card : ℝ)

/-- ALG ning kutilgan yolg'on signallari (tangalar bo'yicha chiziqlilikdan keyin). -/
noncomputable def FA_alg (c θ h : ℝ) : ℝ :=
  ∑ ω, M.μ ω * ∑ w, qv M c θ h w ω * (1 - hit M w ω)

variable {M}

lemma capq_nonneg {c θ h x : ℝ} (hθ : 0 ≤ θ) (hh : 0 ≤ h) : 0 ≤ capq c θ h x := by
  unfold capq; split_ifs <;> linarith

lemma capq_le {c θ h x : ℝ} (hθh : θ ≤ h) (hh : 0 ≤ h) : capq c θ h x ≤ h := by
  unfold capq; split_ifs <;> linarith

lemma capq_pos_imp {c θ h x : ℝ} (hq : capq c θ h x ≠ 0) : c ≤ x := by
  unfold capq at hq; split_ifs at hq with h1 h2
  · exact h1.le
  · exact h2.ge
  · exact absurd rfl hq

lemma qv_congr (c θ h : ℝ) (w : W) {ω ω' : Ω} (hi : M.info w ω = M.info w ω') :
    qv M c θ h w ω = qv M c θ h w ω' := by
  unfold qv; rw [post_congr M w hi]

/-- ALG krediti = `∑ μ ∑ₑ (1 - ∏_{w∈elig}(1 - q_w))` (mustaqil tangalardan hisoblangan). -/
theorem C_alg_eq (c θ h : ℝ) :
    C_alg M c θ h = ∑ ω, M.μ ω * ∑ e, (1 - ∏ w ∈ M.elig ω e, (1 - qv M c θ h w ω)) := by
  unfold C_alg
  apply sum_congr rfl; intro ω _
  congr 1
  simp_rw [natCast_card_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  exact coinW_hit (fun w => qv M c θ h w ω) (M.elig ω e)

/-- Kesishmaslik ostida hodisalar bo'yicha yig'indi = oynalar bo'yicha `hit` bilan yig'indi. -/
lemma sum_elig_eq (hdisj : ∀ ω e e', e ≠ e' → Disjoint (M.elig ω e) (M.elig ω e'))
    (ω : Ω) (f : W → ℝ) :
    ∑ e, ∑ w ∈ M.elig ω e, f w = ∑ w, f w * hit M w ω := by
  have h1 : ∀ e, ∑ w ∈ M.elig ω e, f w = ∑ w, if w ∈ M.elig ω e then f w else 0 := by
    intro e; rw [sum_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  unfold hit
  by_cases hex : ∃ e, w ∈ M.elig ω e
  · obtain ⟨e0, he0⟩ := hex
    rw [if_pos ⟨e0, he0⟩, mul_one, sum_eq_single e0]
    · rw [if_pos he0]
    · intro e _ hne
      rw [if_neg]
      exact fun hw => Finset.disjoint_left.1 (hdisj ω e e0 hne) hw he0
    · intro h; exact absurd (mem_univ e0) h
  · rw [if_neg hex, mul_zero]
    apply sum_eq_zero; intro e _
    rw [if_neg]; exact fun hw => hex ⟨e, hw⟩

lemma odds_low {c x : ℝ} (hc1 : c < 1) (hx : x ≤ c) : x ≤ c / (1 - c) * (1 - x) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith

lemma odds_high {c x : ℝ} (hc1 : c < 1) (hx : c ≤ x) : c / (1 - c) * (1 - x) ≤ x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith

/-- **Asosiy teorema (R004, capped-monoton quyi chegara).**

Norasmiy da'vo: chekli ekzogen cooldown'siz modelda, aniq posterior skor bo'yicha
`q(η) = h·1[η>c] + θ·1[η=c]` qoidasi, budjetga mos bo'lsa, istalgan moslashgan (tarixni
ko'ruvchi) OPT ga nisbatan `E C_opt ≤ (1/h + 1 + m h) · E C_alg`.

Farazlar: `μ ≥ 0`; har `ω` da hodisalarning `elig` to'plamlari kesishmaydi (`hdisj`);
`|elig ω e| ≤ m`; `0 ≤ c < 1`, `0 ≤ θ ≤ h`, `0 < h ≤ 1`; budjet: `c = 0` (budjet tugamagan,
past qism bo'sh) yoki `FA_opt ≤ FA_alg` (mos budjet `B`, OPT budjet ichida).

Isbot: OPT hodisalari "yuqori" (`η > c` da OPT signali bor — ALG bitta urinishda `≥ h`) va
"past" (faqat `η ≤ c` signallari) ga ajraladi; past qism `≤ odds(c)·FA_opt ≤ odds(c)·FA_alg ≤
E rawHits_alg` (tower bilan); `rawHits ≤ (1+mh) E C_alg` mahsulot tengsizligidan.
Manba: R004 (koordinator topshirig'i, 2026-11-27). Formal versiya zaifroq emas, ammo
uzluksiz vaqt / `L,H,D` ga bog'lanish formallashtirilmagan (`m` — `|elig|` chegarasi). -/
theorem capped_rate_penalty (hμ : ∀ ω, 0 ≤ M.μ ω)
    (hdisj : ∀ ω e e', e ≠ e' → Disjoint (M.elig ω e) (M.elig ω e'))
    (m : ℕ) (hm : ∀ ω e, (M.elig ω e).card ≤ m)
    {c θ h : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hθ0 : 0 ≤ θ) (hθh : θ ≤ h)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (a : W → I → Bool) :
    C_opt M a ≤ (1 / h + 1 + m * h) * C_alg M c θ h +
      c / (1 - c) * (FA_opt M a - FA_alg M c θ h) := by
  set q := qv M c θ h with hq
  set P : Ω → E → ℝ := fun ω e => 1 - ∏ w ∈ M.elig ω e, (1 - q w ω) with hP
  set low : W → Ω → ℝ := fun w ω =>
    if a w (M.info w ω) = true ∧ post M w ω ≤ c then 1 else 0 with hlow
  set odds := c / (1 - c) with hodds
  have hodds0 : 0 ≤ odds := div_nonneg hc0 (by linarith)
  have hq0 : ∀ w ω, 0 ≤ q w ω := fun w ω => capq_nonneg hθ0 hh0.le
  have hqh : ∀ w ω, q w ω ≤ h := fun w ω => capq_le hθh hh0.le
  have hq1 : ∀ w ω, q w ω ≤ 1 := fun w ω => (hqh w ω).trans hh1
  have hP0 : ∀ ω e, 0 ≤ P ω e := by
    intro ω e
    simp only [hP]
    have hle : ∏ w ∈ M.elig ω e, (1 - q w ω) ≤ 1 :=
      prod_le_one₀ (fun w _ => by linarith [hq1 w ω]) (fun w _ => by linarith [hq0 w ω])
    linarith
  have hlow0 : ∀ w ω, 0 ≤ low w ω := fun w ω => by simp only [hlow]; split_ifs <;> norm_num
  have hA : C_alg M c θ h = ∑ ω, M.μ ω * ∑ e, P ω e := C_alg_eq c θ h
  -- 1-qadam: har hodisa bo'yicha
  have step1 : ∀ ω e, (if ∃ w ∈ M.elig ω e, a w (M.info w ω) = true then (1 : ℝ) else 0)
      ≤ P ω e / h + ∑ w ∈ M.elig ω e, low w ω := by
    intro ω e
    have hs0 : 0 ≤ ∑ w ∈ M.elig ω e, low w ω := sum_nonneg fun w _ => hlow0 w ω
    have hPh : 0 ≤ P ω e / h := div_nonneg (hP0 ω e) hh0.le
    split_ifs with hcr
    · by_cases hhi : ∃ w ∈ M.elig ω e, a w (M.info w ω) = true ∧ c < post M w ω
      · obtain ⟨w, hw, -, hcw⟩ := hhi
        have hqw : q w ω = h := by simp only [hq, qv, capq, if_pos hcw]
        have := one_sub_prod_ge_single (M.elig ω e) (fun w => q w ω) (fun w _ => hq0 w ω)
          (fun w _ => hq1 w ω) hw
        simp only [hqw] at this
        have : 1 ≤ P ω e / h := by rw [le_div_iff₀ hh0]; simpa [hP] using this
        linarith
      · obtain ⟨w, hw, haw⟩ := hcr
        have hpw : post M w ω ≤ c := by
          by_contra hcon; exact hhi ⟨w, hw, haw, lt_of_not_ge hcon⟩
        have hl : low w ω = 1 := by simp only [hlow]; rw [if_pos ⟨haw, hpw⟩]
        have := single_le_sum (fun w _ => hlow0 w ω) hw
        rw [hl] at this
        linarith
    · linarith
  -- 2-qadam: OPT ≤ A/h + Low
  have step2 : C_opt M a ≤ (1 / h) * C_alg M c θ h + ∑ ω, M.μ ω * ∑ w, low w ω * hit M w ω := by
    rw [hA, mul_sum, ← sum_add_distrib]
    unfold C_opt
    apply sum_le_sum; intro ω _
    rw [natCast_card_filter, ← sum_elig_eq hdisj ω (fun w => low w ω)]
    rw [show 1 / h * (M.μ ω * ∑ e, P ω e) + M.μ ω * ∑ e, ∑ w ∈ M.elig ω e, low w ω =
      M.μ ω * ∑ e, (P ω e / h + ∑ w ∈ M.elig ω e, low w ω) by
        rw [sum_add_distrib, ← sum_div]; ring]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => step1 ω e) (hμ ω)
  -- 3-qadam: Low ≤ odds · FA_opt
  have step3 : ∑ ω, M.μ ω * ∑ w, low w ω * hit M w ω ≤ odds * FA_opt M a := by
    unfold FA_opt
    rw [sum_mu_sum_comm, sum_mu_sum_comm, mul_sum]
    apply sum_le_sum; intro w _
    have e1 := tower hμ w (fun ω => low w ω) (fun ω ω' hi => by
      simp only [hlow]; rw [hi, post_congr M w hi])
    have e2 := tower_compl hμ w (fun ω => optAlarm M a w ω) (fun ω ω' hi => by
      unfold optAlarm; rw [hi])
    simp only [← mul_assoc]
    rw [← e1, ← e2, mul_sum]
    apply sum_le_sum; intro ω _
    have hp0 := post_nonneg hμ w ω
    have hp1 := post_le_one hμ w ω
    simp only [hlow, optAlarm]
    by_cases ha : a w (M.info w ω) = true
    · by_cases hp : post M w ω ≤ c
      · simp only [ha, hp, and_self, if_true, mul_one]
        have bound := mul_le_mul_of_nonneg_left (odds_low hc1 hp) (hμ ω)
        change M.μ ω * post M w ω ≤ odds * (M.μ ω * (1 - post M w ω))
        calc M.μ ω * post M w ω ≤ M.μ ω * (c / (1 - c) * (1 - post M w ω)) := bound
             _ = _ := by rw [hodds]; ring
      · simp [ha, hp]
        exact mul_nonneg hodds0 (mul_nonneg (hμ ω) (sub_nonneg.mpr hp1))
    · simp [ha]
  -- 5-qadam: odds · FA_alg ≤ Raw
  have step5 : odds * FA_alg M c θ h ≤ ∑ ω, M.μ ω * ∑ w, q w ω * hit M w ω := by
    unfold FA_alg
    rw [sum_mu_sum_comm, sum_mu_sum_comm, mul_sum]
    apply sum_le_sum; intro w _
    have e1 := tower hμ w (fun ω => q w ω) (fun ω ω' hi => qv_congr c θ h w hi)
    have e2 := tower_compl hμ w (fun ω => q w ω) (fun ω ω' hi => qv_congr c θ h w hi)
    simp only [← mul_assoc]
    rw [← e1, ← e2, mul_sum]
    apply sum_le_sum; intro ω _
    by_cases hz : q w ω = 0
    · rw [hz]; simp
    · have hcp : c ≤ post M w ω := capq_pos_imp hz
      have hm0 : 0 ≤ M.μ ω * q w ω := mul_nonneg (hμ ω) (hq0 w ω)
      calc odds * (M.μ ω * q w ω * (1 - post M w ω)) =
             (M.μ ω * q w ω) * (c / (1 - c) * (1 - post M w ω)) := by rw [hodds]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (odds_high hc1 hcp) hm0
  -- 6-qadam: Raw ≤ (1 + m h) · A
  have step6 : ∑ ω, M.μ ω * ∑ w, q w ω * hit M w ω ≤ (1 + m * h) * C_alg M c θ h := by
    rw [hA, mul_sum]
    apply sum_le_sum; intro ω _
    rw [← sum_elig_eq hdisj ω (fun w => q w ω)]
    rw [mul_left_comm (1 + (m:ℝ) * h) (M.μ ω)]
    apply mul_le_mul_of_nonneg_left _ (hμ ω)
    rw [mul_sum]
    apply sum_le_sum; intro e _
    have hbound := one_sub_prod_ge_capped (M.elig ω e) (fun w => q w ω) m h hh0.le
      (fun w _ => hq0 w ω) (fun w _ => hq1 w ω) (fun w _ => hqh w ω) (hm ω e)
    rw [div_le_iff₀ (by positivity)] at hbound
    simpa only [hP, mul_comm (1 + (m:ℝ) * h)] using hbound
  change C_opt M a ≤ (1 / h + 1 + m * h) * C_alg M c θ h +
    odds * (FA_opt M a - FA_alg M c θ h)
  linarith [step2, step3, step5, step6]

/-- Matching the expected cost, or filling the entire score population, removes the
linear budget penalty. -/
theorem capped_rate (hμ : ∀ ω, 0 ≤ M.μ ω)
    (hdisj : ∀ ω e e', e ≠ e' → Disjoint (M.elig ω e) (M.elig ω e'))
    (m : ℕ) (hm : ∀ ω e, (M.elig ω e).card ≤ m)
    {c θ h : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hθ0 : 0 ≤ θ) (hθh : θ ≤ h)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (a : W → I → Bool) (hbud : c = 0 ∨ FA_opt M a ≤ FA_alg M c θ h) :
    C_opt M a ≤ (1 / h + 1 + m * h) * C_alg M c θ h := by
  have hp := capped_rate_penalty hμ hdisj m hm hc0 hc1 hθ0 hθh hh0 hh1 a
  rcases hbud with hz | hb
  · simpa [hz] using hp
  · have hcost := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc0 (by linarith : 0 ≤ 1-c))
          (sub_nonpos.mpr hb)
    linarith

/-- Square-root specialization, for every finite comparator using its available information. -/
theorem capped_rate_sqrt (hμ : ∀ ω, 0 ≤ M.μ ω)
    (hdisj : ∀ ω e e', e ≠ e' → Disjoint (M.elig ω e) (M.elig ω e'))
    (m : ℕ) (hm : 1 ≤ m) (hcap : ∀ ω e, (M.elig ω e).card ≤ m)
    {c θ : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / Real.sqrt m)
    (a : W → I → Bool) (hb : c = 0 ∨ FA_opt M a ≤ FA_alg M c θ (1 / Real.sqrt m)) :
    C_opt M a ≤ (1 + 2 * Real.sqrt m) * C_alg M c θ (1 / Real.sqrt m) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)
  have hr1 : 1 ≤ Real.sqrt (m:ℝ) := by nlinarith
  have h := capped_rate hμ hdisj m hcap hc hc' hθ hθ' (one_div_pos.mpr hr)
    ((div_le_one hr).2 hr1) a hb
  have hid : 1 / (1 / Real.sqrt (m:ℝ)) + 1 + m * (1 / Real.sqrt (m:ℝ)) =
      1 + 2 * Real.sqrt (m:ℝ) := by field_simp; nlinarith
  rwa [hid] at h

end Model

end R004Rate
end CyberLean
