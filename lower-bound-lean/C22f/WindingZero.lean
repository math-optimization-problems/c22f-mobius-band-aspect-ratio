module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.HeineCantor


@[expose] public section

namespace PaperMobiusC22f

open Real Complex

private lemma prod_range_div_nonzero {n : ℕ} {u : ℕ → ℂ} (hu : ∀ k ≤ n, u k ≠ 0) :
    (∏ k ∈ Finset.range n, (u (k + 1) / u k)) = u n / u 0 := by
  induction n with
  | zero =>
    simp [div_self (hu 0 le_rfl)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => hu k (hk.trans (Nat.le_succ m)))]
    have hm : u m ≠ 0 := hu m (Nat.le_succ m)
    have h0 : u 0 ≠ 0 := hu 0 (Nat.zero_le _)
    field_simp [hm, h0]

private lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  left
  show 0 < z.re
  have hre : 1 - z.re ≤ ‖z - 1‖ := by
    calc 1 - z.re = (1 - z).re := by simp
      _ ≤ ‖1 - z‖ := Complex.re_le_norm _
      _ = ‖z - 1‖ := norm_sub_rev _ _
  linarith only [hz, hre]

private lemma exp_arg_mul_I_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h := Complex.norm_mul_exp_arg_mul_I z
  apply mul_left_cancel₀ hn
  rw [h, mul_div_cancel₀ _ hn]

theorem exists_zero_of_cylinder_odd {F : ℝ × ℝ → ℂ}
    (hcont : Continuous F)
    (hbot : ∀ x : ℝ, F (x, 0) = 1)
    (htop : ∀ x : ℝ, F (x, 1) = -1)
    (hodd : ∀ x d : ℝ, 0 ≤ d → d ≤ 1 → F (x + d, 1 - d) = -F (x, d)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ Set.Ioo (0 : ℝ) 1, F (x, d) = 0 := by
  by_contra hno
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hne : ∀ p ∈ K, F p ≠ 0 := by
    rintro ⟨x, d⟩ ⟨hx, hd⟩ h0
    by_cases hd0 : d = 0
    · subst hd0
      have h1 : (0 : ℂ) = 1 := h0.symm.trans (hbot x)
      exact zero_ne_one h1
    · by_cases hd1 : d = 1
      · subst hd1
        have h1 : (0 : ℂ) = -1 := h0.symm.trans (htop x)
        norm_num at h1
      · exact hno ⟨x, hx, d, ⟨lt_of_le_of_ne hd.1 (Ne.symm hd0), lt_of_le_of_ne hd.2 hd1⟩, h0⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne (hcont.norm.continuousOn)
  set M₀ : ℝ := ‖F p₀‖
  have hM₀_pos : 0 < M₀ := norm_pos_iff.mpr (hne p₀ hp₀)
  have hM₀_le : ∀ p ∈ K, M₀ ≤ ‖F p‖ := fun p hp => hmin hp
  have hunif : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (M₀ / 2) (by linarith only [hM₀_pos])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : 1 / (N : ℝ) < δ := by
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ hle
    exact (div_lt_iff₀ hN_rpos).mpr (by
      have h2 := (div_lt_iff₀ hδ_pos).mp h1
      linarith only [h2])
  let H : ℝ → ℝ → ℝ × ℝ := fun s t => ((1 - s) * (1 - t), t)
  have hH_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H s t ∈ K := by
    intro s hs t ht
    refine ⟨⟨mul_nonneg (by linarith only [hs.2]) (by linarith only [ht.2]), ?_⟩, ht⟩
    calc (1 - s) * (1 - t) ≤ 1 * 1 :=
          mul_le_mul (by linarith only [hs.1]) (by linarith only [ht.1])
            (by linarith only [ht.2]) zero_le_one
      _ = 1 := one_mul 1
  let r : ℕ → ℝ → ℂ := fun k s =>
    F (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ))) / F (H s ((k : ℝ) / (N : ℝ)))
  have ht_mem : ∀ k ≤ N, ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    exact ⟨div_nonneg (Nat.cast_nonneg k) hN_rpos.le,
      (div_le_one hN_rpos).mpr (by exact_mod_cast hk)⟩
  have hr_slit : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) 1, r k s ∈ Complex.slitPlane := by
    intro k hk s hs
    have hk0 : H s ((k : ℝ) / (N : ℝ)) ∈ K := hH_mem s hs _ (ht_mem k hk.le)
    have hk1 : H s (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ K := hH_mem s hs _ (ht_mem (k + 1) hk)
    have hdist : dist (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ))) (H s ((k : ℝ) / (N : ℝ))) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      have hdiff_t : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      constructor
      · have hdiff_x : (1 - s) * (1 - (((k + 1 : ℕ) : ℝ) / (N : ℝ))) -
            (1 - s) * (1 - ((k : ℝ) / (N : ℝ))) = -(1 - s) * (1 / (N : ℝ)) := by
          have hsub : (1 - (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - (1 - ((k : ℝ) / (N : ℝ))) =
              -(1 / (N : ℝ)) := by linarith only [hdiff_t]
          rw [← mul_sub, hsub]; ring
        rw [hdiff_x, abs_mul, abs_neg, abs_of_nonneg (by linarith only [hs.2]),
            abs_of_pos (div_pos one_pos hN_rpos)]
        calc (1 - s) * (1 / (N : ℝ)) ≤ 1 * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hs.1]) (div_nonneg zero_le_one hN_rpos.le)
          _ = 1 / (N : ℝ) := one_mul _
          _ < δ := hstep_lt
      · rw [hdiff_t, abs_of_pos (div_pos one_pos hN_rpos)]
        exact hstep_lt
    have hF_dist : ‖F (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - F (H s ((k : ℝ) / (N : ℝ)))‖ < M₀ / 2 := by
      simpa [dist_eq_norm] using hδ _ hk1 _ hk0 hdist
    have hden_ne : F (H s ((k : ℝ) / (N : ℝ))) ≠ 0 := hne _ hk0
    have hnorm_sub : ‖r k s - 1‖ < 1 := by
      have hsub : r k s - 1 =
          (F (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - F (H s ((k : ℝ) / (N : ℝ)))) /
            F (H s ((k : ℝ) / (N : ℝ))) := by
        dsimp only [r]
        field_simp [hden_ne]
      rw [hsub, norm_div]
      have hden_ge : M₀ ≤ ‖F (H s ((k : ℝ) / (N : ℝ)))‖ := hM₀_le _ hk0
      rw [div_lt_one (lt_of_lt_of_le hM₀_pos hden_ge)]
      linarith only [hF_dist, hden_ge, hM₀_pos]
    exact mem_slitPlane_of_norm_sub_one_lt_one hnorm_sub
  let W : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, Complex.arg (r k s)
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := by
    have hterm : ∀ k < N, ContinuousOn (fun s : ℝ => Complex.arg (r k s)) (Set.Icc (0 : ℝ) 1) := by
      intro k hklt s hs
      have hr_cont : ContinuousAt (r k) s := by
        have hH1 : Continuous (fun u : ℝ => H u (((k + 1 : ℕ) : ℝ) / (N : ℝ))) :=
          ((continuous_const.sub continuous_id).mul continuous_const).prodMk continuous_const
        have hH0 : Continuous (fun u : ℝ => H u ((k : ℝ) / (N : ℝ))) :=
          ((continuous_const.sub continuous_id).mul continuous_const).prodMk continuous_const
        exact ((hcont.comp hH1).continuousAt).div ((hcont.comp hH0).continuousAt)
          (hne _ (hH_mem s hs _ (ht_mem k hklt.le)))
      exact ((Complex.continuousAt_arg (hr_slit k hklt s hs)).comp hr_cont).continuousWithinAt
    have hsum_cont : ∀ m ≤ N, ContinuousOn (fun s : ℝ => ∑ k ∈ Finset.range m, Complex.arg (r k s))
        (Set.Icc (0 : ℝ) 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using (continuousOn_const (c := (0 : ℝ)) (s := Set.Icc (0 : ℝ) 1))
      | succ m ih =>
        intro hm s hs
        have h1 := ih (Nat.le_of_succ_le hm) s hs
        have h2 := hterm m (Nat.lt_of_succ_le hm) s hs
        exact (h1.add h2).congr
          (fun t _ => Finset.sum_range_succ (fun k => Complex.arg (r k t)) m)
          (Finset.sum_range_succ (fun k => Complex.arg (r k s)) m)
    exact hsum_cont N le_rfl
  have hW_exp : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((W s : ℂ) * Complex.I) = -1 := by
    intro s hs
    let u : ℕ → ℂ := fun k =>
      F (H s ((k : ℝ) / (N : ℝ))) / (‖F (H s ((k : ℝ) / (N : ℝ)))‖ : ℂ)
    have hu_ne : ∀ k ≤ N, u k ≠ 0 := by
      intro k hk
      have hFne : F (H s ((k : ℝ) / (N : ℝ))) ≠ 0 := hne _ (hH_mem s hs _ (ht_mem k hk))
      exact div_ne_zero hFne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFne))
    have hsum_exp : Complex.exp ((W s : ℂ) * Complex.I) =
        ∏ k ∈ Finset.range N, Complex.exp ((Complex.arg (r k s) : ℂ) * Complex.I) := by
      dsimp only [W]
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [hsum_exp]
    have hprod_eq : (∏ k ∈ Finset.range N, Complex.exp ((Complex.arg (r k s) : ℂ) * Complex.I)) =
        ∏ k ∈ Finset.range N, (u (k + 1) / u k) := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hklt : k < N := Finset.mem_range.mp hk
      have hr_ne : r k s ≠ 0 := Complex.slitPlane_ne_zero (hr_slit k hklt s hs)
      rw [exp_arg_mul_I_eq_div_norm hr_ne]
      dsimp only [r, u]
      rw [norm_div, Complex.ofReal_div]
      have h0 : F (H s ((k : ℝ) / (N : ℝ))) ≠ 0 := hne _ (hH_mem s hs _ (ht_mem k hklt.le))
      have h1 : F (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ≠ 0 := hne _ (hH_mem s hs _ (ht_mem (k + 1) hklt))
      have hn0 : (‖F (H s ((k : ℝ) / (N : ℝ)))‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hn1 : (‖F (H s (((k + 1 : ℕ) : ℝ) / (N : ℝ)))‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
      field_simp [h0, h1, hn0, hn1]
    rw [hprod_eq, prod_range_div_nonzero hu_ne]
    have hu0 : u 0 = 1 := by
      dsimp only [u, H]
      simp [hbot]
    have huN : u N = -1 := by
      dsimp only [u, H]
      rw [div_self hN_rpos.ne', htop]
      simp
    rw [hu0, huN, div_one]
  have hW_odd_pi : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, W s = (2 * (n : ℝ) + 1) * Real.pi := by
    intro s hs
    have he1 : Complex.exp (((W s - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have hsub : ((W s - Real.pi : ℝ) : ℂ) * Complex.I =
          (W s : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [hsub, Complex.exp_sub, hW_exp s hs, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he1
    have hdiv : ((W s - Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination hn
    have hre := congrArg Complex.re hdiv
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
               Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at hre
    exact ⟨n, by linarith only [hre]⟩
  have hW_eq : W 0 = W 1 := by
    obtain ⟨n₀, hn₀⟩ := hW_odd_pi 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨n₁, hn₁⟩ := hW_odd_pi 1 ⟨zero_le_one, le_rfl⟩
    by_contra hneW
    have hne_n : n₀ ≠ n₁ := by
      intro heq; subst heq; exact hneW (hn₀.trans hn₁.symm)
    have heven_contra : ∀ m : ℤ, (2 * (m : ℝ)) * Real.pi ∈ W '' Set.Icc (0 : ℝ) 1 → False := by
      rintro m ⟨s, hs, hWs⟩
      have hexp1 : Complex.exp ((W s : ℂ) * Complex.I) = 1 := by
        rw [hWs]
        have heq : ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [heq]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hW_exp s hs] at hexp1
      norm_num at hexp1
    rcases lt_or_gt_of_ne hne_n with hlt | hgt
    · have hle : (n₀ + 1 : ℤ) ≤ n₁ := Int.add_one_le_iff.mpr hlt
      have hle_r : (n₀ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hle
      have hmem : (2 * ((n₀ + 1 : ℤ) : ℝ)) * Real.pi ∈ Set.Icc (W 0) (W 1) := by
        rw [hn₀, hn₁, Int.cast_add, Int.cast_one]
        constructor <;> nlinarith only [Real.pi_pos, hle_r]
      exact heven_contra (n₀ + 1) (intermediate_value_Icc zero_le_one hW_cont hmem)
    · have hle : (n₁ + 1 : ℤ) ≤ n₀ := Int.add_one_le_iff.mpr hgt
      have hle_r : (n₁ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hle
      have hmem : (2 * ((n₁ + 1 : ℤ) : ℝ)) * Real.pi ∈ Set.Icc (W 1) (W 0) := by
        rw [hn₀, hn₁, Int.cast_add, Int.cast_one]
        constructor <;> nlinarith only [Real.pi_pos, hle_r]
      exact heven_contra (n₁ + 1) (intermediate_value_Icc' zero_le_one hW_cont hmem)
  have hW_neg : W 0 = -W 1 := by
    dsimp only [W]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect (fun k => -Complex.arg (r k 1)) N]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hklt : k < N := Finset.mem_range.mp hk
    set j : ℕ := N - 1 - k
    have hjlt : j < N := by omega
    have hr_inv : r k 0 = (r j 1)⁻¹ := by
      dsimp only [r, H]
      have h1 : 1 - (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = ((j : ℝ) / (N : ℝ)) := by
        have hnat : j + (k + 1) = N := by omega
        have hreal : (j : ℝ) + ((k + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        field_simp [hN_rpos.ne']
        linarith only [hreal]
      have h0 : 1 - ((k : ℝ) / (N : ℝ)) = (((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have hnat : (j + 1) + k = N := by omega
        have hreal : ((j + 1 : ℕ) : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        field_simp [hN_rpos.ne']
        linarith only [hreal]
      have hodd1 : F ((1 - 0) * (1 - (((k + 1 : ℕ) : ℝ) / (N : ℝ))),
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) = -F (0, (j : ℝ) / (N : ℝ)) := by
        have hjm := ht_mem j hjlt.le
        have h := hodd 0 ((j : ℝ) / (N : ℝ)) hjm.1 hjm.2
        have heq1 : (0 : ℝ) + (j : ℝ) / (N : ℝ) =
            (1 - 0) * (1 - (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by linarith only [h1]
        have heq2 : 1 - (j : ℝ) / (N : ℝ) = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by linarith only [h1]
        rw [heq1, heq2] at h
        exact h
      have hodd0 : F ((1 - 0) * (1 - ((k : ℝ) / (N : ℝ))), ((k : ℝ) / (N : ℝ))) =
          -F (0, (((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        have hjm := ht_mem (j + 1) hjlt
        have h := hodd 0 (((j + 1 : ℕ) : ℝ) / (N : ℝ)) hjm.1 hjm.2
        have heq1 : (0 : ℝ) + (((j + 1 : ℕ) : ℝ) / (N : ℝ)) =
            (1 - 0) * (1 - ((k : ℝ) / (N : ℝ))) := by linarith only [h0]
        have heq2 : 1 - (((j + 1 : ℕ) : ℝ) / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) := by linarith only [h0]
        rw [heq1, heq2] at h
        exact h
      rw [hodd1, hodd0]
      simp only [sub_self, zero_mul, neg_div_neg_eq, inv_div]
    rw [hr_inv, Complex.arg_inv]
    split_ifs with hpi
    · exact absurd hpi (Complex.slitPlane_arg_ne_pi (hr_slit j hjlt 1 ⟨zero_le_one, le_rfl⟩))
    · rfl
  have hW1_zero : W 1 = 0 := by linarith only [hW_eq, hW_neg]
  have hcontra := hW_exp 1 ⟨zero_le_one, le_rfl⟩
  rw [hW1_zero] at hcontra
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hcontra
  norm_num at hcontra

end PaperMobiusC22f
