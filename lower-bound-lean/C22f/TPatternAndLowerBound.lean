module

public import C22f.Defs
public import C22f.WindingZero


@[expose] public section

namespace PaperMobiusC22f

open Real Complex


private def dot3 (v w : R3) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

private def cross3 (v w : R3) : R3 :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

private def normSq3 (v : R3) : ℝ := dot3 v v

private def sub3 (p q : R3) : R3 := fun i => p i - q i

private def add3 (p q : R3) : R3 := fun i => p i + q i

private def smul3 (c : ℝ) (v : R3) : R3 := fun i => c * v i

private lemma eucDist_eq_sqrt_normSq3 (p q : R3) :
    eucDist p q = Real.sqrt (normSq3 (sub3 p q)) := by
  unfold eucDist normSq3 dot3 sub3
  congr 1
  change (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = _
  ring

private lemma eucDist_symm (p q : R3) : eucDist p q = eucDist q p := by
  unfold eucDist
  congr 1
  ring

private lemma dot3_symm (v w : R3) : dot3 v w = dot3 w v := by
  unfold dot3; ring

private lemma dot3_neg_left (v w : R3) : dot3 (fun i => -v i) w = -dot3 v w := by
  unfold dot3; ring

private lemma dot3_neg_right (v w : R3) : dot3 v (fun i => -w i) = -dot3 v w := by
  unfold dot3; ring

private lemma cross3_neg_right (v w : R3) : cross3 v (fun i => -w i) = cross3 w v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_neg_left (v w : R3) : cross3 (fun i => -v i) w = cross3 w v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma normSq3_nonneg (v : R3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private lemma coord_sub_le_eucDist (p q : R3) (i : Fin 3) :
    |p i - q i| ≤ eucDist p q := by
  unfold eucDist
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ (p 0 - q 0) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (p 1 - q 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (p 2 - q 2) ^ 2 := sq_nonneg _
  fin_cases i
  · change (p 0 - q 0) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2
    linarith only [h0, h1, h2]
  · change (p 1 - q 1) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2
    linarith only [h0, h1, h2]
  · change (p 2 - q 2) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2
    linarith only [h0, h1, h2]

private lemma eq_zero_of_normSq3_eq_zero {v : R3} (hv : normSq3 v = 0) :
    ∀ i : Fin 3, v i = 0 := by
  unfold normSq3 dot3 at hv
  have h0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
  have h1 : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
  have h2 : 0 ≤ v 2 * v 2 := mul_self_nonneg (v 2)
  have hv0 : v 0 = 0 := mul_self_eq_zero.mp (by linarith only [hv, h0, h1, h2])
  have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by linarith only [hv, h0, h1, h2])
  have hv2 : v 2 = 0 := mul_self_eq_zero.mp (by linarith only [hv, h0, h1, h2])
  intro i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma normSq3_eq_sum_sq_onb {e₁ e₂ : R3}
    (h1 : dot3 e₁ e₁ = 1) (h2 : dot3 e₂ e₂ = 1) (h12 : dot3 e₁ e₂ = 0) (w : R3) :
    normSq3 w = (dot3 w e₁) ^ 2 + (dot3 w e₂) ^ 2 + (dot3 w (cross3 e₁ e₂)) ^ 2 := by
  have hgram : normSq3 w * (dot3 e₁ e₁ * dot3 e₂ e₂ - (dot3 e₁ e₂) ^ 2) -
      (dot3 w (cross3 e₁ e₂)) ^ 2 =
      (dot3 w e₁) ^ 2 * dot3 e₂ e₂ + (dot3 w e₂) ^ 2 * dot3 e₁ e₁ -
      2 * dot3 w e₁ * dot3 w e₂ * dot3 e₁ e₂ := by
    unfold normSq3 dot3 cross3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, h2, h12] at hgram
  linarith only [hgram]

private lemma coplanar_decomp {e₁ e₂ w : R3}
    (h1 : dot3 e₁ e₁ = 1) (h2 : dot3 e₂ e₂ = 1) (h12 : dot3 e₁ e₂ = 0)
    (hcop : dot3 w (cross3 e₁ e₂) = 0) :
    ∀ i : Fin 3, w i = dot3 w e₁ * e₁ i + dot3 w e₂ * e₂ i := by
  set r : R3 := fun i => w i - (dot3 w e₁ * e₁ i + dot3 w e₂ * e₂ i)
  have hr1 : dot3 r e₁ = 0 := by
    have hcalc : dot3 r e₁ = dot3 w e₁ - dot3 w e₁ * dot3 e₁ e₁ - dot3 w e₂ * dot3 e₂ e₁ := by
      unfold r dot3; ring
    rw [hcalc, h1, dot3_symm e₂ e₁, h12]; ring
  have hr2 : dot3 r e₂ = 0 := by
    have hcalc : dot3 r e₂ = dot3 w e₂ - dot3 w e₁ * dot3 e₁ e₂ - dot3 w e₂ * dot3 e₂ e₂ := by
      unfold r dot3; ring
    rw [hcalc, h2, h12]; ring
  have hr3 : dot3 r (cross3 e₁ e₂) = 0 := by
    have h1c : dot3 e₁ (cross3 e₁ e₂) = 0 := by
      unfold dot3 cross3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h2c : dot3 e₂ (cross3 e₁ e₂) = 0 := by
      unfold dot3 cross3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcalc : dot3 r (cross3 e₁ e₂) =
        dot3 w (cross3 e₁ e₂) - dot3 w e₁ * dot3 e₁ (cross3 e₁ e₂) -
        dot3 w e₂ * dot3 e₂ (cross3 e₁ e₂) := by
      unfold r dot3; ring
    rw [hcalc, hcop, h1c, h2c]; ring
  have hr0 : normSq3 r = 0 := by
    rw [normSq3_eq_sum_sq_onb h1 h2 h12 r, hr1, hr2, hr3]
    norm_num
  intro i
  have hi := eq_zero_of_normSq3_eq_zero hr0 i
  dsimp only [r] at hi
  linarith only [hi]


private lemma lemma_A1_alg (r₁ r₂ h : ℝ) :
    Real.sqrt ((r₁ - r₂) ^ 2 + 4 * h ^ 2) ≤
      Real.sqrt (r₁ ^ 2 + h ^ 2) + Real.sqrt (r₂ ^ 2 + h ^ 2) := by
  have h1 : 0 ≤ r₁ ^ 2 + h ^ 2 := by positivity
  have h2 : 0 ≤ r₂ ^ 2 + h ^ 2 := by positivity
  have hprod : h ^ 2 - r₁ * r₂ ≤ Real.sqrt ((r₁ ^ 2 + h ^ 2) * (r₂ ^ 2 + h ^ 2)) := by
    by_cases hneg : h ^ 2 - r₁ * r₂ ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · have hpos : 0 ≤ h ^ 2 - r₁ * r₂ := le_of_not_ge hneg
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (h * (r₁ + r₂))])
  have hsq : (r₁ - r₂) ^ 2 + 4 * h ^ 2 ≤
      (Real.sqrt (r₁ ^ 2 + h ^ 2) + Real.sqrt (r₂ ^ 2 + h ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1]
    linarith only [hprod]
  have hrhs_nn : 0 ≤ Real.sqrt (r₁ ^ 2 + h ^ 2) + Real.sqrt (r₂ ^ 2 + h ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

private lemma sqrt_three_lt_of_schwartz_ineqs {lam τ : ℝ}
    (hdelta : Real.sqrt (1 + τ ^ 2) + Real.sqrt (5 + τ ^ 2) < 2 * lam)
    (hnu : 2 * Real.sqrt (5 + τ ^ 2) - 2 * τ < 2 * lam) :
    Real.sqrt 3 < lam := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases htau : 1 / Real.sqrt 3 ≤ τ
  · have htau_sq : 1 / 3 ≤ τ ^ 2 := by
      have h1 : (1 / Real.sqrt 3) ^ 2 ≤ τ ^ 2 := by
        nlinarith only [htau, div_pos one_pos hs3_pos]
      have h2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, hs3_sq]
      linarith only [h1, h2]
    have hA : 2 / Real.sqrt 3 ≤ Real.sqrt (1 + τ ^ 2) := by
      rw [← Real.sqrt_sq (div_nonneg (by norm_num) hs3_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      have heq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
      linarith only [htau_sq, heq]
    have hB : 4 / Real.sqrt 3 ≤ Real.sqrt (5 + τ ^ 2) := by
      rw [← Real.sqrt_sq (div_nonneg (by norm_num) hs3_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      have heq : (4 / Real.sqrt 3) ^ 2 = 16 / 3 := by rw [div_pow, hs3_sq]; norm_num
      linarith only [htau_sq, heq]
    have hsum : 2 / Real.sqrt 3 + 4 / Real.sqrt 3 = 2 * Real.sqrt 3 := by
      field_simp [hs3_pos.ne']
      linarith only [hs3_sq]
    linarith only [hA, hB, hsum, hdelta]
  · have htau_lt : τ < 1 / Real.sqrt 3 := lt_of_not_ge htau
    have hprod_lt : Real.sqrt 3 * τ < 1 := by
      have := (lt_div_iff₀ hs3_pos).mp htau_lt
      linarith only [this]
    have hC : Real.sqrt 3 + τ < Real.sqrt (5 + τ ^ 2) := by
      by_cases hneg : Real.sqrt 3 + τ ≤ 0
      · exact hneg.trans_lt (Real.sqrt_pos.mpr (by positivity))
      · have hpos : 0 ≤ Real.sqrt 3 + τ := le_of_not_ge hneg
        rw [← Real.sqrt_sq hpos]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        nlinarith only [hs3_sq, hprod_lt]
    linarith only [hC, hnu]


private lemma bend_shift_int {lam : ℝ} {b a : ℝ → ℝ}
    (hper : ∀ s : ℝ, b (s + 1) = a s + lam ∧ a (s + 1) = b s + lam) (s : ℝ) :
    ∀ k : ℤ,
      (∃ m : ℤ, k = m + m ∧ b (s + (k : ℝ)) = b s + (k : ℝ) * lam ∧
        a (s + (k : ℝ)) = a s + (k : ℝ) * lam) ∨
      (∃ m : ℤ, k = m + m + 1 ∧ b (s + (k : ℝ)) = a s + (k : ℝ) * lam ∧
        a (s + (k : ℝ)) = b s + (k : ℝ) * lam) := by
  have hstep_pos : ∀ n : ℕ,
      (∃ m : ℤ, (n : ℤ) = m + m ∧ b (s + (n : ℝ)) = b s + (n : ℝ) * lam ∧
        a (s + (n : ℝ)) = a s + (n : ℝ) * lam) ∨
      (∃ m : ℤ, (n : ℤ) = m + m + 1 ∧ b (s + (n : ℝ)) = a s + (n : ℝ) * lam ∧
        a (s + (n : ℝ)) = b s + (n : ℝ) * lam) := by
    intro n
    induction n with
    | zero =>
      left; exact ⟨0, by norm_num, by simp, by simp⟩
    | succ n ih =>
      rcases ih with ⟨m, hm, hb, ha⟩ | ⟨m, hm, hb, ha⟩
      · right
        refine ⟨m, by omega, ?_, ?_⟩
        · have heq : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by push_cast; ring
          rw [heq, (hper _).1, ha]; push_cast; ring
        · have heq : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by push_cast; ring
          rw [heq, (hper _).2, hb]; push_cast; ring
      · left
        refine ⟨m + 1, by omega, ?_, ?_⟩
        · have heq : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by push_cast; ring
          rw [heq, (hper _).1, ha]; push_cast; ring
        · have heq : s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 := by push_cast; ring
          rw [heq, (hper _).2, hb]; push_cast; ring
  have hstep_neg : ∀ n : ℕ,
      (∃ m : ℤ, (-(n : ℤ)) = m + m ∧ b (s - (n : ℝ)) = b s - (n : ℝ) * lam ∧
        a (s - (n : ℝ)) = a s - (n : ℝ) * lam) ∨
      (∃ m : ℤ, (-(n : ℤ)) = m + m + 1 ∧ b (s - (n : ℝ)) = a s - (n : ℝ) * lam ∧
        a (s - (n : ℝ)) = b s - (n : ℝ) * lam) := by
    intro n
    induction n with
    | zero =>
      left; exact ⟨0, by norm_num, by simp, by simp⟩
    | succ n ih =>
      have hback : ∀ t : ℝ, b (t - 1) = a t - lam ∧ a (t - 1) = b t - lam := by
        intro t
        have h := hper (t - 1)
        rw [sub_add_cancel] at h
        exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
      rcases ih with ⟨m, hm, hb, ha⟩ | ⟨m, hm, hb, ha⟩
      · right
        refine ⟨m - 1, by omega, ?_, ?_⟩
        · have heq : s - ((n + 1 : ℕ) : ℝ) = (s - (n : ℝ)) - 1 := by push_cast; ring
          rw [heq, (hback _).1, ha]; push_cast; ring
        · have heq : s - ((n + 1 : ℕ) : ℝ) = (s - (n : ℝ)) - 1 := by push_cast; ring
          rw [heq, (hback _).2, hb]; push_cast; ring
      · left
        refine ⟨m, by omega, ?_, ?_⟩
        · have heq : s - ((n + 1 : ℕ) : ℝ) = (s - (n : ℝ)) - 1 := by push_cast; ring
          rw [heq, (hback _).1, ha]; push_cast; ring
        · have heq : s - ((n + 1 : ℕ) : ℝ) = (s - (n : ℝ)) - 1 := by push_cast; ring
          rw [heq, (hback _).2, hb]; push_cast; ring
  intro k
  cases k with
  | ofNat n =>
    simpa using hstep_pos n
  | negSucc n =>
    have h := hstep_neg (n + 1)
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp [Int.negSucc_eq]
    have hint : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hcast, hint]
    rcases h with ⟨m, hm, hb, ha⟩ | ⟨m, hm, hb, ha⟩
    · left; refine ⟨m, hm, ?_, ?_⟩
      · have harg : s + -((n + 1 : ℕ) : ℝ) = s - ((n + 1 : ℕ) : ℝ) := by ring
        rw [harg, hb]; ring
      · have harg : s + -((n + 1 : ℕ) : ℝ) = s - ((n + 1 : ℕ) : ℝ) := by ring
        rw [harg, ha]; ring
    · right; refine ⟨m, hm, ?_, ?_⟩
      · have harg : s + -((n + 1 : ℕ) : ℝ) = s - ((n + 1 : ℕ) : ℝ) := by ring
        rw [harg, hb]; ring
      · have harg : s + -((n + 1 : ℕ) : ℝ) = s - ((n + 1 : ℕ) : ℝ) := by ring
        rw [harg, ha]; ring

theorem ruled_mobius_gt_sqrt_three (lam : ℝ) (I : ℝ × ℝ → R3)
    (hband : IsRuledPaperMobiusBand lam I) :
    Real.sqrt 3 < lam := by
  rcases hband with ⟨hlam_pos, hmob, hinj, hshort, b, a, hb_cont, ha_cont, hper, hdisj, hlin, hlen⟩
  have hmob_top_plus : ∀ x : ℝ, I (x + lam, 0) = I (x, 1) := fun x => by
    simpa using hmob x 1
  have hmob_top_minus : ∀ x : ℝ, I (x - lam, 0) = I (x, 1) := fun x => by
    have h := hmob (x - lam) 0
    simpa [sub_add_cancel] using h.symm
  have hshort0 : ∀ x₁ x₂ : ℝ, eucDist (I (x₁, 0)) (I (x₂, 0)) ≤ |x₁ - x₂| := fun x₁ x₂ => by
    have h := hshort x₁ 0 x₂ 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    simpa [Real.sqrt_sq_eq_abs] using h
  have hshort1 : ∀ x₁ x₂ : ℝ, eucDist (I (x₁, 1)) (I (x₂, 1)) ≤ |x₁ - x₂| := fun x₁ x₂ => by
    have h := hshort x₁ 1 x₂ 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    simpa [Real.sqrt_sq_eq_abs] using h
  have hab_lt : ∀ s : ℝ, |a s - b s| < lam / 2 := by
    intro s
    set t := a s - b s
    have hle1 : Real.sqrt (t ^ 2 + 1) ≤ |lam - t| := by
      have h1 := hshort0 (b s) (a s - lam)
      rw [hmob_top_minus, hlen s] at h1
      have heq : b s - (a s - lam) = lam - t := by dsimp only [t]; ring
      rwa [heq] at h1
    have hle2 : Real.sqrt (t ^ 2 + 1) ≤ |lam + t| := by
      have h1 := hshort0 (b s) (a s + lam)
      rw [hmob_top_plus, hlen s] at h1
      have heq : |b s - (a s + lam)| = |lam + t| := by
        rw [← abs_neg]; congr 1; dsimp only [t]; ring
      rwa [heq] at h1
    have hsq1 : t ^ 2 + 1 ≤ (lam - t) ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hle1
      rw [Real.mul_self_sqrt (by positivity), ← sq, sq_abs] at h
      exact h
    have hsq2 : t ^ 2 + 1 ≤ (lam + t) ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hle2
      rw [Real.mul_self_sqrt (by positivity), ← sq, sq_abs] at h
      exact h
    rw [abs_lt]
    constructor <;> nlinarith only [hlam_pos, hsq1, hsq2]
  have hb_inj : Function.Injective b := by
    intro s₁ s₂ heq
    have hmeq : MobiusEquiv lam ((1 - 0) * b s₁ + 0 * a s₁, 0)
        ((1 - 0) * b s₂ + 0 * a s₂, 0) :=
      ⟨0, Or.inl ⟨by simp [heq], rfl⟩⟩
    obtain ⟨k, hk⟩ := hdisj s₁ s₂ 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ hmeq
    rcases bend_shift_int hper s₁ k with ⟨m, hm, hb_eq, _⟩ | ⟨m, hm, hb_eq, _⟩
    · rw [hk, hb_eq] at heq
      have hkl : (k : ℝ) * lam = 0 := by linarith only [heq]
      have hk0 : (k : ℝ) = 0 := (mul_eq_zero.mp hkl).resolve_right hlam_pos.ne'
      linarith only [hk, hk0]
    · rw [hk, hb_eq] at heq
      have hab_eq : a s₁ - b s₁ = -(k : ℝ) * lam := by linarith only [heq]
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
        have hkne : k ≠ 0 := by omega
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        exact_mod_cast h1
      have hlt := hab_lt s₁
      rw [hab_eq, abs_mul, abs_neg, abs_of_pos hlam_pos] at hlt
      nlinarith only [hlt, hk_abs, hlam_pos]
  have hb_mono : StrictMono b := by
    rcases hb_cont.strictMono_of_inj hb_inj with hmono | hanti
    · exact hmono
    · exfalso
      have hlt : b 2 < b 0 := hanti (by norm_num)
      have hb2 : b 2 = b 0 + 2 * lam := by
        have h1 := (hper 1).1
        have h0 := (hper 0).2
        have h2eq : (2 : ℝ) = 1 + 1 := by norm_num
        have h1eq : (1 : ℝ) = 0 + 1 := by norm_num
        rw [h2eq, h1, h1eq, h0]; ring
      linarith only [hlt, hb2, hlam_pos]
  have ha_mono : StrictMono a := by
    intro s₁ s₂ hlt
    have h1 := hb_mono (show s₁ + 1 < s₂ + 1 by linarith only [hlt])
    rw [(hper s₁).1, (hper s₂).1] at h1
    linarith only [h1]
  let P0 : ℝ → R3 := fun s => I (b s, 0)
  let P1 : ℝ → R3 := fun s => I (a s, 1)
  let v : ℝ → R3 := fun s => sub3 (P1 s) (P0 s)
  let ell : ℝ → ℝ := fun s => Real.sqrt ((a s - b s) ^ 2 + 1)
  let u : ℝ → R3 := fun s => smul3 (ell s)⁻¹ (v s)
  let m : ℝ → R3 := fun s => smul3 (1 / 2) (add3 (P0 s) (P1 s))
  have hell_ge1 : ∀ s : ℝ, 1 ≤ ell s := fun s => by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((a s - b s) ^ 2 + 1) :=
          Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (a s - b s)])
  have hell_pos : ∀ s : ℝ, 0 < ell s := fun s => lt_of_lt_of_le zero_lt_one (hell_ge1 s)
  have hv_normSq : ∀ s : ℝ, normSq3 (v s) = (ell s) ^ 2 := fun s => by
    have h2 : Real.sqrt (normSq3 (v s)) = ell s := by
      rw [← eucDist_eq_sqrt_normSq3, eucDist_symm]
      exact hlen s
    have h3 := congrArg (fun x => x ^ 2) h2
    rwa [Real.sq_sqrt (normSq3_nonneg _)] at h3
  have hu_unit : ∀ s : ℝ, dot3 (u s) (u s) = 1 := fun s => by
    have hcalc : dot3 (u s) (u s) = (ell s)⁻¹ ^ 2 * normSq3 (v s) := by
      unfold u smul3 normSq3 dot3; ring
    rw [hcalc, hv_normSq s]
    have hne : ell s ≠ 0 := (hell_pos s).ne'
    field_simp [hne]
  have hP0_cont : ∀ i : Fin 3, Continuous (fun s : ℝ => P0 s i) := by
    intro i
    rw [Metric.continuous_iff]
    intro s ε hε
    rw [Metric.continuous_iff] at hb_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := hb_cont s ε hε
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [Real.dist_eq]
    have hcoord : |P0 t i - P0 s i| ≤ eucDist (P0 t) (P0 s) := coord_sub_le_eucDist _ _ i
    have hbd := hshort0 (b t) (b s)
    have hlt := hδ t ht
    rw [Real.dist_eq] at hlt
    exact lt_of_le_of_lt (hcoord.trans hbd) hlt
  have hP1_cont : ∀ i : Fin 3, Continuous (fun s : ℝ => P1 s i) := by
    intro i
    rw [Metric.continuous_iff]
    intro s ε hε
    rw [Metric.continuous_iff] at ha_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := ha_cont s ε hε
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [Real.dist_eq]
    have hcoord : |P1 t i - P1 s i| ≤ eucDist (P1 t) (P1 s) := coord_sub_le_eucDist _ _ i
    have hbd := hshort1 (a t) (a s)
    have hlt := hδ t ht
    rw [Real.dist_eq] at hlt
    exact lt_of_le_of_lt (hcoord.trans hbd) hlt
  have hell_cont : Continuous ell :=
    Real.continuous_sqrt.comp (((ha_cont.sub hb_cont).pow 2).add continuous_const)
  have hu_cont : ∀ i : Fin 3, Continuous (fun s : ℝ => u s i) := fun i =>
    (hell_cont.inv₀ (fun s => (hell_pos s).ne')).mul ((hP1_cont i).sub (hP0_cont i))
  have hm_cont : ∀ i : Fin 3, Continuous (fun s : ℝ => m s i) := fun i =>
    continuous_const.mul ((hP0_cont i).add (hP1_cont i))
  have hP0_shift : ∀ s : ℝ, P0 (s + 1) = P1 s := fun s => by
    dsimp only [P0, P1]; rw [(hper s).1, hmob_top_plus]
  have hP1_shift : ∀ s : ℝ, P1 (s + 1) = P0 s := fun s => by
    dsimp only [P0, P1]; rw [(hper s).2]; simpa using hmob (b s) 0
  have hell_shift : ∀ s : ℝ, ell (s + 1) = ell s := fun s => by
    dsimp only [ell]; rw [(hper s).1, (hper s).2]; congr 1; ring
  have hu_shift : ∀ s : ℝ, u (s + 1) = fun i => -u s i := fun s => by
    ext i
    dsimp only [u, smul3, v, sub3]
    rw [hell_shift s, hP0_shift s, hP1_shift s]
    ring
  have hm_shift : ∀ s : ℝ, m (s + 1) = m s := fun s => by
    ext i
    dsimp only [m, smul3, add3]
    rw [hP0_shift s, hP1_shift s]
    ring
  let gFun : ℝ × ℝ → ℝ := fun p => dot3 (u p.1) (u (p.1 + p.2))
  let hFun : ℝ × ℝ → ℝ := fun p => dot3 (sub3 (m p.1) (m (p.1 + p.2))) (cross3 (u p.1) (u (p.1 + p.2)))
  let F : ℝ × ℝ → ℂ := fun p => (gFun p : ℂ) + (hFun p : ℂ) * Complex.I
  have hF_cont : Continuous F := by
    have hg_cont : Continuous gFun := by
      unfold gFun dot3
      exact (((hu_cont 0).comp continuous_fst).mul ((hu_cont 0).comp (continuous_fst.add continuous_snd))).add
        ((((hu_cont 1).comp continuous_fst).mul ((hu_cont 1).comp (continuous_fst.add continuous_snd)))
        ) |>.add (((hu_cont 2).comp continuous_fst).mul ((hu_cont 2).comp (continuous_fst.add continuous_snd)))
    have hh_cont : Continuous hFun := by
      unfold hFun dot3 cross3 sub3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hdm : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => m p.1 i - m (p.1 + p.2) i) := fun i =>
        ((hm_cont i).comp continuous_fst).sub ((hm_cont i).comp (continuous_fst.add continuous_snd))
      have hu1 : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => u p.1 i) := fun i =>
        (hu_cont i).comp continuous_fst
      have hu2 : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => u (p.1 + p.2) i) := fun i =>
        (hu_cont i).comp (continuous_fst.add continuous_snd)
      exact ((hdm 0).mul (((hu1 1).mul (hu2 2)).sub ((hu1 2).mul (hu2 1)))).add
        ((hdm 1).mul (((hu1 2).mul (hu2 0)).sub ((hu1 0).mul (hu2 2)))) |>.add
        ((hdm 2).mul (((hu1 0).mul (hu2 1)).sub ((hu1 1).mul (hu2 0))))
    exact (Complex.continuous_ofReal.comp hg_cont).add
      ((Complex.continuous_ofReal.comp hh_cont).mul continuous_const)
  have hF_bot : ∀ x : ℝ, F (x, 0) = 1 := by
    intro x
    apply Complex.ext
    · simp only [F, gFun, hFun, add_zero, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
        Complex.one_re, hu_unit x]
      ring
    · simp only [F, gFun, hFun, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero,
        add_zero, zero_add, Complex.one_im]
      unfold dot3 sub3; ring
  have hF_top : ∀ x : ℝ, F (x, 1) = -1 := by
    intro x
    apply Complex.ext
    · simp only [F, gFun, hFun, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
        Complex.neg_re, Complex.one_re]
      rw [hu_shift x, dot3_neg_right, hu_unit x]; ring
    · simp only [F, gFun, hFun, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero,
        add_zero, zero_add, Complex.neg_im, Complex.one_im]
      rw [hm_shift x]
      unfold dot3 sub3; ring
  have hF_odd : ∀ x d : ℝ, 0 ≤ d → d ≤ 1 → F (x + d, 1 - d) = -F (x, d) := by
    intro x d _ _
    have hsum : x + d + (1 - d) = x + 1 := by ring
    apply Complex.ext
    · simp only [F, gFun, hFun, hsum, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
        Complex.neg_re]
      rw [hu_shift x, dot3_neg_right, dot3_symm]; ring
    · simp only [F, gFun, hFun, hsum, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero,
        add_zero, zero_add, Complex.neg_im]
      rw [hu_shift x, hm_shift x, cross3_neg_right]
      unfold dot3 sub3; ring
  obtain ⟨x₀, _, d₀, hd₀, hFz⟩ := exists_zero_of_cylinder_odd hF_cont hF_bot hF_top hF_odd
  have hg0 : dot3 (u x₀) (u (x₀ + d₀)) = 0 := by
    have hre := congrArg Complex.re hFz
    simpa [F, gFun] using hre
  have hh0 : dot3 (sub3 (m x₀) (m (x₀ + d₀))) (cross3 (u x₀) (u (x₀ + d₀))) = 0 := by
    have him := congrArg Complex.im hFz
    simpa [F, hFun] using him
  have hLemmaG : ∀ s₁ s₂ : ℝ, s₁ < s₂ → s₂ < s₁ + 1 →
      dot3 (u s₁) (u s₂) = 0 →
      dot3 (sub3 (m s₁) (m s₂)) (cross3 (u s₁) (u s₂)) = 0 →
      ell s₂ / 2 < |dot3 (sub3 (m s₁) (m s₂)) (u s₂)| →
      Real.sqrt 3 < lam := by
    intro s₁ s₂ hs12 hs21 horth hcop hmiss
    set e₁ : R3 := u s₁
    set e₂ : R3 := u s₂
    set α : ℝ := dot3 (sub3 (m s₁) (m s₂)) e₁
    set β : ℝ := dot3 (sub3 (m s₁) (m s₂)) e₂
    set O : R3 := fun i => m s₁ i - α * e₁ i
    have hO_eq2 : ∀ i : Fin 3, O i = m s₂ i + β * e₂ i := by
      intro i
      have hd := coplanar_decomp (hu_unit s₁) (hu_unit s₂) horth hcop i
      dsimp only [sub3, e₁, e₂, α, β, O] at hd ⊢
      linarith only [hd]
    have hP0_1 : ∀ i : Fin 3, P0 s₁ i = O i + (α - ell s₁ / 2) * e₁ i := by
      intro i
      have hne : ell s₁ ≠ 0 := (hell_pos s₁).ne'
      dsimp only [O, e₁, u, smul3, v, sub3, m, add3]
      field_simp [hne]; ring
    have hP1_1 : ∀ i : Fin 3, P1 s₁ i = O i + (α + ell s₁ / 2) * e₁ i := by
      intro i
      have hne : ell s₁ ≠ 0 := (hell_pos s₁).ne'
      dsimp only [O, e₁, u, smul3, v, sub3, m, add3]
      field_simp [hne]; ring
    have hP0_2 : ∀ i : Fin 3, P0 s₂ i = O i + (-β - ell s₂ / 2) * e₂ i := by
      intro i
      rw [hO_eq2 i]
      have hne : ell s₂ ≠ 0 := (hell_pos s₂).ne'
      dsimp only [e₂, u, smul3, v, sub3, m, add3]
      field_simp [hne]; ring
    have hP1_2 : ∀ i : Fin 3, P1 s₂ i = O i + (-β + ell s₂ / 2) * e₂ i := by
      intro i
      rw [hO_eq2 i]
      have hne : ell s₂ ≠ 0 := (hell_pos s₂).ne'
      dsimp only [e₂, u, smul3, v, sub3, m, add3]
      field_simp [hne]; ring
    have hdist_axes : ∀ r s : ℝ,
        eucDist (fun i => O i + r * e₁ i) (fun i => O i + s * e₂ i) =
          Real.sqrt (r ^ 2 + s ^ 2) := by
      intro r s
      rw [eucDist_eq_sqrt_normSq3]
      congr 1
      have hcalc : normSq3 (sub3 (fun i => O i + r * e₁ i) (fun i => O i + s * e₂ i)) =
          r ^ 2 * dot3 e₁ e₁ - 2 * r * s * dot3 e₁ e₂ + s ^ 2 * dot3 e₂ e₂ := by
        unfold normSq3 dot3 sub3; ring
      rw [hcalc, hu_unit s₁, hu_unit s₂, horth]; ring
    set r₁ : ℝ := α - ell s₁ / 2
    set r₂ : ℝ := α + ell s₁ / 2
    have hr_diff : (r₁ - r₂) ^ 2 = (a s₁ - b s₁) ^ 2 + 1 := by
      have heq : (r₁ - r₂) ^ 2 = (ell s₁) ^ 2 := by dsimp only [r₁, r₂]; ring
      rw [heq, Real.sq_sqrt (by positivity)]
    set t : ℝ := a s₁ - b s₁
    have hL1_le_top : Real.sqrt (1 + t ^ 2) ≤ lam - t := by
      have h1 := hshort1 (a s₁) (b s₁ + lam)
      have hshift : I (b s₁ + lam, 1) = P0 s₁ := by
        rw [← (hper s₁).2]; exact hP1_shift s₁
      rw [hshift, eucDist_symm, hlen s₁] at h1
      have habs : |a s₁ - (b s₁ + lam)| = lam - t := by
        have hlt := hab_lt s₁
        rw [abs_lt] at hlt
        rw [← abs_neg, abs_of_pos (by linarith only [hlt.2, hlam_pos])]
        dsimp only [t]; ring
      rw [habs] at h1
      simpa [add_comm, t] using h1
    have hL1_le_bot : Real.sqrt (1 + t ^ 2) ≤ lam + t := by
      have h1 := hshort0 (b s₁) (a s₁ + lam)
      rw [hmob_top_plus, hlen s₁] at h1
      have habs : |b s₁ - (a s₁ + lam)| = lam + t := by
        have hlt := hab_lt s₁
        rw [abs_lt] at hlt
        rw [← abs_neg, abs_of_pos (by linarith only [hlt.1, hlam_pos])]
        dsimp only [t]; ring
      rw [habs] at h1
      simpa [add_comm, t] using h1
    by_cases hbeta : 0 ≤ β
    ·
      have hβ_gt : ell s₂ / 2 < β := by rwa [abs_of_nonneg hbeta] at hmiss
      set h : ℝ := -β - ell s₂ / 2
      have hh_sq : 1 < h ^ 2 := by
        have h1 : 1 ≤ ell s₂ := hell_ge1 s₂
        have h2 : ell s₂ < -h := by dsimp only [h]; linarith only [hβ_gt]
        nlinarith only [h1, h2]
      have hvee_gt : Real.sqrt (5 + t ^ 2) <
          eucDist (P0 s₁) (P0 s₂) + eucDist (P0 s₂) (P1 s₁) := by
        have hd1 : eucDist (P0 s₁) (P0 s₂) = Real.sqrt (r₁ ^ 2 + h ^ 2) := by
          have hp1 : P0 s₁ = fun i => O i + r₁ * e₁ i := funext hP0_1
          have hp2 : P0 s₂ = fun i => O i + h * e₂ i := funext hP0_2
          rw [hp1, hp2, hdist_axes]
        have hd2 : eucDist (P0 s₂) (P1 s₁) = Real.sqrt (r₂ ^ 2 + h ^ 2) := by
          rw [eucDist_symm]
          have hp1 : P1 s₁ = fun i => O i + r₂ * e₁ i := funext hP1_1
          have hp2 : P0 s₂ = fun i => O i + h * e₂ i := funext hP0_2
          rw [hp1, hp2, hdist_axes]
        rw [hd1, hd2]
        have hA1 := lemma_A1_alg r₁ r₂ h
        have hstrict : Real.sqrt (5 + t ^ 2) < Real.sqrt ((r₁ - r₂) ^ 2 + 4 * h ^ 2) := by
          refine Real.sqrt_lt_sqrt (by positivity) ?_
          rw [hr_diff]
          dsimp only [t]
          linarith only [hh_sq]
        exact hstrict.trans_le hA1
      have hvee_le : eucDist (P0 s₁) (P0 s₂) + eucDist (P0 s₂) (P1 s₁) ≤ lam + t := by
        have hb1 : b s₁ < b s₂ := hb_mono hs12
        have hb2 : b s₂ < a s₁ + lam := by
          rw [← (hper s₁).1]; exact hb_mono hs21
        have h1 : eucDist (P0 s₁) (P0 s₂) ≤ b s₂ - b s₁ := by
          have := hshort0 (b s₁) (b s₂)
          rwa [← abs_neg, neg_sub, abs_of_pos (by linarith only [hb1])] at this
        have h2 : eucDist (P0 s₂) (P1 s₁) ≤ (a s₁ + lam) - b s₂ := by
          have := hshort0 (b s₂) (a s₁ + lam)
          rw [hmob_top_plus] at this
          rwa [← abs_neg, neg_sub, abs_of_pos (by linarith only [hb2])] at this
        dsimp only [t]
        linarith only [h1, h2]
      have hD : Real.sqrt (5 + t ^ 2) < lam + t := hvee_gt.trans_le hvee_le
      exact sqrt_three_lt_of_schwartz_ineqs (τ := t)
        (by linarith only [hL1_le_top, hD]) (by linarith only [hD])
    ·
      have hbeta_neg : β < 0 := lt_of_not_ge hbeta
      have hβ_gt : ell s₂ / 2 < -β := by rwa [abs_of_neg hbeta_neg] at hmiss
      set h : ℝ := -β + ell s₂ / 2
      have hh_sq : 1 < h ^ 2 := by
        have h1 : 1 ≤ ell s₂ := hell_ge1 s₂
        have h2 : ell s₂ < h := by dsimp only [h]; linarith only [hβ_gt]
        nlinarith only [h1, h2]
      have hvee_gt : Real.sqrt (5 + (-t) ^ 2) <
          eucDist (P0 s₁) (P1 s₂) + eucDist (P1 s₂) (P1 s₁) := by
        have hd1 : eucDist (P0 s₁) (P1 s₂) = Real.sqrt (r₁ ^ 2 + h ^ 2) := by
          have hp1 : P0 s₁ = fun i => O i + r₁ * e₁ i := funext hP0_1
          have hp2 : P1 s₂ = fun i => O i + h * e₂ i := funext hP1_2
          rw [hp1, hp2, hdist_axes]
        have hd2 : eucDist (P1 s₂) (P1 s₁) = Real.sqrt (r₂ ^ 2 + h ^ 2) := by
          rw [eucDist_symm]
          have hp1 : P1 s₁ = fun i => O i + r₂ * e₁ i := funext hP1_1
          have hp2 : P1 s₂ = fun i => O i + h * e₂ i := funext hP1_2
          rw [hp1, hp2, hdist_axes]
        rw [hd1, hd2]
        have hA1 := lemma_A1_alg r₁ r₂ h
        have hstrict : Real.sqrt (5 + (-t) ^ 2) < Real.sqrt ((r₁ - r₂) ^ 2 + 4 * h ^ 2) := by
          refine Real.sqrt_lt_sqrt (by positivity) ?_
          rw [hr_diff]
          dsimp only [t]
          linarith only [hh_sq]
        exact hstrict.trans_le hA1
      have hvee_le : eucDist (P0 s₁) (P1 s₂) + eucDist (P1 s₂) (P1 s₁) ≤ lam + (-t) := by
        have ha1 : a s₁ < a s₂ := ha_mono hs12
        have ha2 : a s₂ < b s₁ + lam := by
          rw [← (hper s₁).2]; exact ha_mono hs21
        have h1 : eucDist (P1 s₂) (P1 s₁) ≤ a s₂ - a s₁ := by
          have := hshort1 (a s₂) (a s₁)
          rwa [abs_of_pos (by linarith only [ha1])] at this
        have h2 : eucDist (P0 s₁) (P1 s₂) ≤ (b s₁ + lam) - a s₂ := by
          have := hshort1 (b s₁ + lam) (a s₂)
          have hshift : I (b s₁ + lam, 1) = P0 s₁ := by
            rw [← (hper s₁).2]; exact hP1_shift s₁
          rw [hshift] at this
          rwa [abs_of_pos (by linarith only [ha2])] at this
        dsimp only [t]
        linarith only [h1, h2]
      have hD : Real.sqrt (5 + (-t) ^ 2) < lam + (-t) := hvee_gt.trans_le hvee_le
      have hH : Real.sqrt (1 + (-t) ^ 2) ≤ lam - (-t) := by
        simpa [neg_sq] using hL1_le_bot
      exact sqrt_three_lt_of_schwartz_ineqs (τ := -t)
        (by linarith only [hH, hD]) (by linarith only [hD])
  set s₁ := x₀
  set s₂ := x₀ + d₀
  by_cases hcase : ell s₂ / 2 < |dot3 (sub3 (m s₁) (m s₂)) (u s₂)|
  · exact hLemmaG s₁ s₂ (by linarith only [hd₀.1]) (by linarith only [hd₀.2]) hg0 hh0 hcase
  · have hle2 : |dot3 (sub3 (m s₁) (m s₂)) (u s₂)| ≤ ell s₂ / 2 := le_of_not_gt hcase
    have hcase1 : ell (s₁ + 1) / 2 < |dot3 (sub3 (m s₂) (m (s₁ + 1))) (u (s₁ + 1))| := by
      by_contra hle1
      have hle1' : |dot3 (sub3 (m s₁) (m s₂)) (u s₁)| ≤ ell s₁ / 2 := by
        have h1 : |dot3 (sub3 (m s₂) (m (s₁ + 1))) (u (s₁ + 1))| =
            |dot3 (sub3 (m s₁) (m s₂)) (u s₁)| := by
          rw [hm_shift s₁, hu_shift s₁, dot3_neg_right, abs_neg]
          have hsub : sub3 (m s₂) (m s₁) = fun i => -sub3 (m s₁) (m s₂) i := by
            ext i; unfold sub3; ring
          rw [hsub, dot3_neg_left, abs_neg]
        rw [hell_shift s₁, h1] at hle1
        exact le_of_not_gt hle1
      set α : ℝ := dot3 (sub3 (m s₁) (m s₂)) (u s₁)
      set β : ℝ := dot3 (sub3 (m s₁) (m s₂)) (u s₂)
      set u₁ : ℝ := 1 / 2 - α / ell s₁
      set u₂ : ℝ := 1 / 2 + β / ell s₂
      have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 := abs_le.mp hle1'
        have hp := hell_pos s₁
        constructor
        · dsimp only [u₁]
          have : α / ell s₁ ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith only [h1.2])
          linarith only [this]
        · dsimp only [u₁]
          have : -(1 / 2) ≤ α / ell s₁ := (le_div_iff₀ hp).mpr (by linarith only [h1.1])
          linarith only [this]
      have hu₂_mem : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
        have h2 := abs_le.mp hle2
        have hp := hell_pos s₂
        constructor
        · dsimp only [u₂]
          have : -(1 / 2) ≤ β / ell s₂ := (le_div_iff₀ hp).mpr (by linarith only [h2.1])
          linarith only [this]
        · dsimp only [u₂]
          have : β / ell s₂ ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith only [h2.2])
          linarith only [this]
      have hI_eq : I ((1 - u₁) * b s₁ + u₁ * a s₁, u₁) =
          I ((1 - u₂) * b s₂ + u₂ * a s₂, u₂) := by
        rw [hlin s₁ u₁ hu₁_mem, hlin s₂ u₂ hu₂_mem]
        ext i
        have hdecomp := coplanar_decomp (hu_unit s₁) (hu_unit s₂) hg0 hh0 i
        have hp1 := (hell_pos s₁).ne'
        have hp2 := (hell_pos s₂).ne'
        dsimp only [sub3, α, β, u₁, u₂, m, u, smul3, v, add3, P0, P1] at hdecomp ⊢
        field_simp [hp1, hp2] at hdecomp ⊢
        linarith only [hdecomp]
      have hmeq := hinj _ u₁ _ u₂ hu₁_mem hu₂_mem hI_eq
      obtain ⟨k, hk⟩ := hdisj s₁ s₂ u₁ u₂ hu₁_mem hu₂_mem hmeq
      have hdk : d₀ = (k : ℝ) := by dsimp only [s₁, s₂] at hk; linarith only [hk]
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (hdk ▸ hd₀.1 : (0 : ℝ) < (k : ℝ))
      have hk_lt : k < 1 := by exact_mod_cast (hdk ▸ hd₀.2 : (k : ℝ) < (1 : ℝ))
      omega
    have horth' : dot3 (u s₂) (u (s₁ + 1)) = 0 := by
      rw [hu_shift s₁, dot3_neg_right, dot3_symm, hg0, neg_zero]
    have hcop' : dot3 (sub3 (m s₂) (m (s₁ + 1))) (cross3 (u s₂) (u (s₁ + 1))) = 0 := by
      rw [hm_shift s₁, hu_shift s₁, cross3_neg_right]
      have hsub : sub3 (m s₂) (m s₁) = fun i => -sub3 (m s₁) (m s₂) i := by
        ext i; unfold sub3; ring
      rw [hsub, dot3_neg_left, hh0, neg_zero]
    exact hLemmaG s₂ (s₁ + 1) (by linarith only [hd₀.2]) (by linarith only [hd₀.1])
      horth' hcop' hcase1

theorem c22f_lower_bound_proof :
    (∀ lam : ℝ, ∀ I : ℝ × ℝ → R3,
      IsRuledPaperMobiusBand lam I → c22fLower < lam) ∧
    (∀ lam : ℝ, AdmitsKnottedPaperMobiusBand lam → c22fLower < lam) ∧
    ({lam : ℝ | AdmitsKnottedPaperMobiusBand lam}.Nonempty → c22fLower ≤ c22f) := by
  have hcast : c22fLower = Real.sqrt 3 := by unfold c22fLower; norm_num
  have h1 : ∀ lam : ℝ, ∀ I : ℝ × ℝ → R3, IsRuledPaperMobiusBand lam I → c22fLower < lam := by
    intro lam I hband
    rw [hcast]
    exact ruled_mobius_gt_sqrt_three lam I hband
  have h2 : ∀ lam : ℝ, AdmitsKnottedPaperMobiusBand lam → c22fLower < lam := by
    rintro lam ⟨I, hband, _⟩
    exact h1 lam I hband
  refine ⟨h1, h2, fun hne => ?_⟩
  exact le_csInf hne (fun lam hlam => (h2 lam hlam).le)

end PaperMobiusC22f
