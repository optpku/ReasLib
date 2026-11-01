import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_18
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_30
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_8
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import ReasLib.MergeRecovery.PrivateAccess

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (f : E → EReal) (ω : E → ℝ) (L : NNReal)
variable (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
variable (hf_convex : is_convex_function f)
variable (hω_convex : ConvexOn ℝ Set.univ ω) (hω_smooth : is_l_smooth_on ω Set.univ L)
variable (hreal : ∀ x, ∃ r : ℝ, (f □ ω.toEReal) x = (r : EReal))

include hf_proper hf_closed hf_convex hω_convex hω_smooth hreal

omit hf_closed in
/- Helper for Theorem 5.30: an exact minimizer of the defining slice problem produces the
Euclidean subgradient `∇ ω (x - u)` of the real-valued infimal convolution at `x`. -/
lemma gradientSub_mem_euclideanSubdifferentialAt_infimalConvolution_toReal_of_isMinOn
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    ∇ ω (x - u) ∈ innerProductSubdifferentialAt (fun y ↦ ((f □ ω.toEReal) y).toReal) x := by
  -- Combine the slice subgradient of `f` with the tangent-plane bound for `ω`, and only then
  -- take the infimum over the free comparison point `v`.
  rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff]
  intro y
  let g : E := ∇ ω (x - u)
  have hsub :
      (InnerProductSpace.toDual ℝ E g : Module.Dual ℝ E) ∈ subdifferential f u :=
    gradientSub_mem_subdifferential_of_isMinOn_slice
      (f := f) (ω := ω) (L := L) (hf_proper := hf_proper) (hf_convex := hf_convex)
      (hω_convex := hω_convex) (hω_smooth := hω_smooth) (hreal := hreal) (x := x) (u := u) hu
  have hvalue :
      f u + ω.toEReal (x - u) = (f □ ω.toEReal) x :=
    sliceMinimizer_value_eq_infimalConvolution
      (f := f) (ω := ω) (x := x) (u := u) hu
  have hvalue_inf :
      (⨅ z : E, f z + ω.toEReal (x - z)) = f u + ω.toEReal (x - u) := by
    simpa [infimal_convolution_apply] using hvalue.symm
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hsub
  have hω_diff : Differentiable ℝ ω := fun z ↦ hω_smooth.1 z (by simp)
  have hEReal :
      (f □ ω.toEReal) x + ((inner ℝ g (y - x) : ℝ) : EReal) ≤ (f □ ω.toEReal) y := by
    rw [infimal_convolution_apply]
    refine le_iInf ?_
    intro v
    by_cases hv : v ∈ effective_domain f
    · have hsub_v :
          f u + ((inner ℝ g (v - u) : ℝ) : EReal) ≤ f v := by
        simpa [ge_iff_le, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hsub.2 v hv
      have hω_v_real :
          ω (y - v) ≥ ω (x - u) + inner ℝ g ((y - v) - (x - u)) :=
        convexGradientFirstOrderLowerBoundLocal hω_convex hω_diff (x - u) (y - v)
      have hω_v_coe :
          (((ω (x - u) + inner ℝ g ((y - v) - (x - u)) : ℝ)) : EReal) ≤
            (ω (y - v) : EReal) :=
        EReal.coe_le_coe hω_v_real
      have hω_v :
          ω.toEReal (x - u) + ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal) ≤
            ω.toEReal (y - v) := by
        simpa [Function.toEReal, EReal.coe_add] using hω_v_coe
      have hadd :
          (f u + ((inner ℝ g (v - u) : ℝ) : EReal)) +
              (ω.toEReal (x - u) + ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal)) ≤
            f v + ω.toEReal (y - v) :=
        add_le_add hsub_v hω_v
      have hpair :
          inner ℝ g (v - u) + inner ℝ g ((y - v) - (x - u)) =
            inner ℝ g (y - x) := by
        calc
          inner ℝ g (v - u) + inner ℝ g ((y - v) - (x - u)) =
              inner ℝ g ((v - u) + ((y - v) - (x - u))) := by
                rw [← inner_add_right]
          _ = inner ℝ g (y - x) := by
                congr 1
                abel
      have hslice :
          (⨅ z : E, f z + ω.toEReal (x - z)) + ((inner ℝ g (y - x) : ℝ) : EReal) ≤
            f v + ω.toEReal (y - v) := by
        have hpairE :
            ((inner ℝ g (y - x) : ℝ) : EReal) =
              ((inner ℝ g (v - u) : ℝ) : EReal) +
                ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal) := by
          have hpair' := congrArg (fun t : ℝ ↦ (t : EReal)) hpair.symm
          simpa [EReal.coe_add] using hpair'
        calc
          (⨅ z : E, f z + ω.toEReal (x - z)) + ((inner ℝ g (y - x) : ℝ) : EReal) =
              f u + ω.toEReal (x - u) + ((inner ℝ g (y - x) : ℝ) : EReal) := by
                rw [hvalue_inf]
          _ = f u + ω.toEReal (x - u) +
                (((inner ℝ g (v - u) : ℝ) : EReal) +
                  ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal)) := by
                rw [hpairE]
          _ = f u +
                ((((inner ℝ g (v - u) : ℝ) : EReal) +
                  (ω.toEReal (x - u) +
                    ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal)))) := by
                rw [add_assoc,
                  add_left_comm
                    (ω.toEReal (x - u))
                    (((inner ℝ g (v - u) : ℝ) : EReal))
                    (((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal)),
                  ← add_assoc]
          _ = (f u + ((inner ℝ g (v - u) : ℝ) : EReal)) +
                (ω.toEReal (x - u) + ((inner ℝ g ((y - v) - (x - u)) : ℝ) : EReal)) := by
                rw [← add_assoc]
          _ ≤ f v + ω.toEReal (y - v) := hadd
      simpa using hslice
    · have hv_top : f v = ⊤ := le_antisymm le_top (not_lt.mp hv)
      have htop :
          (f □ ω.toEReal) x + ((inner ℝ g (y - x) : ℝ) : EReal) ≤ ⊤ := le_top
      simpa [hv_top] using htop
  rcases hreal x with ⟨rx, hrx⟩
  rcases hreal y with ⟨ry, hry⟩
  rw [hrx, hry] at hEReal
  have hreal_support :
      rx + inner ℝ g (y - x) ≤ ry := by
    exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_add] using hEReal)
  simpa [g, ge_iff_le, hrx, hry, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
    hreal_support

omit hf_proper hf_closed hf_convex in
/- Helper for Theorem 5.30: comparing an exact Euclidean subgradient with the `ε`-slice upper
model yields a test-direction error bound. -/
lemma source0_subgradient_testDirection_le_epsSliceError
    {x p uε d : E} {ε : ℝ}
    (hp :
      p ∈ innerProductSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    inner ℝ (p - ∇ ω (x - uε)) d ≤ ε + ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
  have hp_support := hp
  rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff] at hp_support
  -- Evaluate the exact support inequality at the displaced point `x + d`.
  have hsupport :
      ((f □ ω.toEReal) x).toReal + inner ℝ p d ≤
        ((f □ ω.toEReal) (x + d)).toReal := by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] using hp_support (x + d)
  -- Compare it with the already proved `ε`-slice quadratic upper model at the same point.
  have hupper :=
    epsSlice_quadraticUpperModel_infimalConvolution_toReal
      (f := f) (ω := ω) (L := L) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
      (hreal := hreal) (x := x) (uε := uε) hε huε (x + d)
  have hshift : (x + d) - x = d := by abel
  have hnorm : x - (x + d) = -d := by abel
  -- Subtract the common value `((f □ ω.toEReal) x).toReal` and collect the remaining terms.
  have hmain :
      ((f □ ω.toEReal) x).toReal + inner ℝ p d ≤
        ((f □ ω.toEReal) x).toReal + ε +
          inner ℝ (∇ ω (x - uε)) d +
            ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
    simpa [hshift, hnorm, norm_neg] using le_trans hsupport hupper
  have hsplit :
      inner ℝ p d =
        inner ℝ (p - ∇ ω (x - uε)) d + inner ℝ (∇ ω (x - uε)) d := by
    calc
      inner ℝ p d = inner ℝ ((p - ∇ ω (x - uε)) + ∇ ω (x - uε)) d := by
        congr 1
        abel
      _ = inner ℝ (p - ∇ ω (x - uε)) d + inner ℝ (∇ ω (x - uε)) d := by
        rw [inner_add_left]
  rw [hsplit] at hmain
  linarith

omit hf_proper hf_closed hf_convex in
/- Helper for Theorem 5.30: every exact Euclidean subgradient at `x` lies within the canonical
`O(√ε)` distance of an `ε`-slice gradient. -/
lemma source0_norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice
    (hL_pos : 0 < L)
    {x p uε : E} {ε : ℝ}
    (hp :
      p ∈ innerProductSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    ‖p - ∇ ω (x - uε)‖ ^ (2 : ℕ) ≤ 2 * (L : ℝ) * ε := by
  have hLreal : 0 < (L : ℝ) := by
    exact_mod_cast hL_pos
  have hLinv_nonneg : 0 ≤ 1 / (L : ℝ) := by
    positivity
  let Δ : E := p - ∇ ω (x - uε)
  -- Route correction: first compare the exact subgradient with the `ε`-slice model for an
  -- arbitrary direction, and only then specialize to the normalized test direction.
  have htest :=
    source0_subgradient_testDirection_le_epsSliceError
      (f := f) (ω := ω) (L := L) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
      (hreal := hreal) (x := x) (p := p) (uε := uε) (d := (1 / (L : ℝ)) • Δ) hp hε huε
  have hinner :
      inner ℝ Δ ((1 / (L : ℝ)) • Δ) = (1 / (L : ℝ)) * ‖Δ‖ ^ (2 : ℕ) := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hquad :
      ((L : ℝ) / 2) * ‖(1 / (L : ℝ)) • Δ‖ ^ (2 : ℕ) =
        (1 / (2 * (L : ℝ))) * ‖Δ‖ ^ (2 : ℕ) := by
    rw [norm_smul, Real.norm_of_nonneg hLinv_nonneg, pow_two]
    field_simp [hLreal.ne']
  rw [hinner, hquad] at htest
  have hscaled_raw :
      (2 * (L : ℝ)) * ((1 / (L : ℝ)) * ‖Δ‖ ^ (2 : ℕ)) ≤
        (2 * (L : ℝ)) * (ε + (1 / (2 * (L : ℝ))) * ‖Δ‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left htest (by positivity)
  have hscaled :
      2 * ‖Δ‖ ^ (2 : ℕ) ≤ 2 * (L : ℝ) * ε + ‖Δ‖ ^ (2 : ℕ) := by
    have hleft :
        (2 * (L : ℝ)) * ((1 / (L : ℝ)) * ‖Δ‖ ^ (2 : ℕ)) = 2 * ‖Δ‖ ^ (2 : ℕ) := by
      field_simp [hLreal.ne']
    have hright :
        (2 * (L : ℝ)) * (ε + (1 / (2 * (L : ℝ))) * ‖Δ‖ ^ (2 : ℕ)) =
          2 * (L : ℝ) * ε + ‖Δ‖ ^ (2 : ℕ) := by
      field_simp [hLreal.ne']
    calc
      2 * ‖Δ‖ ^ (2 : ℕ) = (2 * (L : ℝ)) * ((1 / (L : ℝ)) * ‖Δ‖ ^ (2 : ℕ)) := hleft.symm
      _ ≤ (2 * (L : ℝ)) * (ε + (1 / (2 * (L : ℝ))) * ‖Δ‖ ^ (2 : ℕ)) := hscaled_raw
      _ = 2 * (L : ℝ) * ε + ‖Δ‖ ^ (2 : ℕ) := hright
  -- The normalized step turns the directional comparison into the exact `2 L ε` proximity bound.
  nlinarith [hscaled]

omit hf_proper hf_closed hf_convex in
/- Helper for Theorem 5.30: two exact Euclidean subgradients at the same point are simultaneously
close to the same `ε`-slice gradient, hence close to each other. -/
lemma source0_norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice
    (hL_pos : 0 < L)
    {x p q uε : E} {ε : ℝ}
    (hp :
      p ∈ innerProductSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hq :
      q ∈ innerProductSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    ‖p - q‖ ^ (2 : ℕ) ≤ 8 * (L : ℝ) * ε := by
  let gε : E := ∇ ω (x - uε)
  have hp_bound :=
    source0_norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice
      (f := f) (ω := ω) (L := L) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
      (hreal := hreal) hL_pos (x := x) (p := p) (uε := uε) hp hε huε
  have hq_bound :=
    source0_norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice
      (f := f) (ω := ω) (L := L) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
      (hreal := hreal) hL_pos (x := x) (p := q) (uε := uε) hq hε huε
  -- Rewrite `p - q` through the common comparison point `gε` and apply the triangle inequality.
  have htriangle : ‖p - q‖ ≤ ‖p - gε‖ + ‖q - gε‖ := by
    calc
      ‖p - q‖ = ‖(p - gε) - (q - gε)‖ := by
        congr 1
        abel
      _ ≤ ‖p - gε‖ + ‖q - gε‖ := by
        simpa using norm_sub_le (p - gε) (q - gε)
  have hsquare :
      ‖p - q‖ ^ (2 : ℕ) ≤ (‖p - gε‖ + ‖q - gε‖) ^ (2 : ℕ) := by
    nlinarith [htriangle, norm_nonneg (p - q), norm_nonneg (p - gε), norm_nonneg (q - gε)]
  have hsum :
      (‖p - gε‖ + ‖q - gε‖) ^ (2 : ℕ) ≤ 8 * (L : ℝ) * ε := by
    have hnonneg_p : 0 ≤ ‖p - gε‖ := norm_nonneg _
    have hnonneg_q : 0 ≤ ‖q - gε‖ := norm_nonneg _
    nlinarith [hp_bound, hq_bound, hnonneg_p, hnonneg_q]
  exact le_trans hsquare hsum

omit hf_proper hf_closed in
/- Helper for Theorem 5.30: in the positive-`L` branch, the Euclidean subdifferential of the
real-valued infimal convolution is a singleton at every point. -/
lemma source0_euclideanSubdifferentialAt_infimalConvolution_toReal_eq_singleton
    (hL_pos : 0 < L) (x : E) :
    ∃ g : E,
      innerProductSubdifferentialAt (fun y ↦ ((f □ ω.toEReal) y).toReal) x = {g} := by
  have hLreal : 0 < (L : ℝ) := by
    exact_mod_cast hL_pos
  have hconv :
      ConvexOn ℝ Set.univ (fun y ↦ ((f □ ω.toEReal) y).toReal) :=
    convexOn_infimalConvolution_toReal
      (f := f) (ω := ω) (hf_convex := hf_convex) (hω_convex := hω_convex) (hreal := hreal)
  obtain ⟨φ, hφ⟩ := subdifferentialAt_nonempty_of_convexOn hconv x
  rcases (InnerProductSpace.toDual ℝ E).surjective φ with ⟨g, rfl⟩
  have hg :
      g ∈ innerProductSubdifferentialAt (fun y ↦ ((f □ ω.toEReal) y).toReal) x := by
    simpa [mem_innerProductSubdifferentialAt_iff, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
      using hφ
  refine ⟨g, ?_⟩
  ext q
  constructor
  · intro hq
    by_cases hqg : q = g
    · simp [hqg]
    · let ε : ℝ := ‖q - g‖ ^ (2 : ℕ) / (16 * (L : ℝ))
      have hε_pos : 0 < ε := by
        have hqg_norm : 0 < ‖q - g‖ := by
          apply norm_pos_iff.mpr
          simpa [sub_eq_zero] using hqg
        have hqg_sq : 0 < ‖q - g‖ ^ (2 : ℕ) := by
          nlinarith [hqg_norm]
        dsimp [ε]
        exact div_pos hqg_sq (by positivity)
      obtain ⟨uε, huε⟩ :=
        exists_epsSlice_lt_infimalConvolution
          (f := f) (ω := ω) (hreal := hreal) (x := x) (ε := ε) hε_pos
      have hpair :=
        source0_norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice
          (f := f) (ω := ω) (L := L) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
          (hreal := hreal) hL_pos (x := x) (p := q) (q := g) (uε := uε) hq hg hε_pos huε
      have hrewrite : 8 * (L : ℝ) * ε = (‖q - g‖ ^ (2 : ℕ)) / 2 := by
        dsimp [ε]
        field_simp [hLreal.ne']
        ring
      rw [hrewrite] at hpair
      have hqg_sq : 0 < ‖q - g‖ ^ (2 : ℕ) := by
        have hqg_norm : 0 < ‖q - g‖ := by
          apply norm_pos_iff.mpr
          simpa [sub_eq_zero] using hqg
        nlinarith [hqg_norm]
      nlinarith
  · intro hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact hg

omit hf_proper hf_closed hf_convex hω_convex hω_smooth hreal

end
