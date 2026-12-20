/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WeightedL1Box
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValueBox
public import ReasLib.Optimization.Proximal.Separable
public import ReasLib.Optimization.Proximal.Operators.TwoSidedSoftThresholding
public import ReasLib.Optimization.LevelSetProjection

/-!
# Weighted ℓ¹ proximal mappings and box-constrained projections

The weighted ℓ¹ penalty on a symmetric coordinate box splits into scalar
penalties. Its proximal mapping is a singleton obtained by soft-thresholding
each coordinate by its weight and clipping to the box. For the projection
onto the intersection of the box with a weighted ℓ¹ sublevel set, the
clipped point suffices when it is feasible. Otherwise a root of the
nonincreasing constraint residual gives the multiplier for the thresholds.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped TwoSidedSoftThreshold

private theorem extendedIndicator_abs_eq_box_indicator
    (α : ENNReal) (t : ℝ) :
    extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| =
      extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
  -- Both indicators are controlled by the same scalar box-membership condition.
  by_cases ht : ENNReal.ofReal |t| ≤ α
  · have hmem :
        |t| ∈ {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} := by
      refine ⟨abs_nonneg t, ?_⟩
      have hmemE : (((ENNReal.ofReal |t| : ENNReal) : EReal)) ≤ (α : EReal) := by
        exact_mod_cast ht
      simpa using hmemE
    calc
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| = 0 :=
        extendedIndicator_of_mem hmem
      _ = extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
        simp [extendedIndicator, ht]
  · have hnot_mem :
        |t| ∉ {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} := by
      intro hmem
      have hmemE : (((ENNReal.ofReal |t| : ENNReal) : EReal)) ≤ (α : EReal) := by
        simpa using hmem.2
      exact ht (by exact_mod_cast hmemE)
    calc
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| = ⊤ :=
        extendedIndicator_of_not_mem hnot_mem
      _ = extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
        simp [extendedIndicator, ht]

private theorem truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty
    (μ : NNReal) (α : ENNReal) :
    truncated_linear_penalty (μ : ℝ) α ∘ abs =
      absoluteValueBoxPenalty μ α := by
  funext t
  -- Unfold both scalar owners and rewrite the interval indicator through `abs`.
  simp [absoluteValueBoxPenalty, truncated_linear_penalty, Function.comp_apply,
    extendedIndicator_abs_eq_box_indicator, add_comm]

private theorem signTypeSignCoe_eq_realSign (x : ℝ) :
    (((SignType.sign x : SignType) : ℝ)) = Real.sign x := by
  -- Compare the three scalar sign regimes directly.
  obtain hxneg | hzero | hxpos := lt_trichotomy x 0
  · rw [_root_.sign_neg hxneg, SignType.coe_neg_one, Real.sign_of_neg hxneg]
  · simp [hzero, Real.sign_zero]
  · rw [_root_.sign_pos hxpos, SignType.coe_one, Real.sign_of_pos hxpos]

private theorem absSoftThresholding_eq_posPart_sub
    (lam : NNReal) (x : ℝ) :
    |soft_thresholding (lam : ℝ) x| = max (|x| - (lam : ℝ)) 0 := by
  by_cases hx : x = 0
  · -- At the origin, soft-thresholding vanishes.
    simp [hx, soft_thresholding_apply]
  · -- Away from the origin, the sign factor has absolute value one.
    have hsign : |(((SignType.sign x : SignType) : ℝ))| = 1 := by
      obtain hxneg | hxpos := lt_or_gt_of_ne hx
      · rw [signTypeSignCoe_eq_realSign]
        simp [Real.sign_of_neg hxneg]
      · rw [signTypeSignCoe_eq_realSign]
        simp [Real.sign_of_pos hxpos]
    calc
      |soft_thresholding (lam : ℝ) x| = |(|x| - (lam : ℝ))⁺ * (((SignType.sign x : SignType) : ℝ))| := by
        simp [soft_thresholding_apply]
      _ = |(|x| - (lam : ℝ))⁺| * |(((SignType.sign x : SignType) : ℝ))| := by
        rw [abs_mul]
      _ = (|x| - (lam : ℝ))⁺ := by
        rw [hsign, mul_one, abs_of_nonneg (by positivity)]
      _ = max (|x| - (lam : ℝ)) 0 := by
        simp [posPart]

private theorem softThresholding_eq_abs_mul_realSign
    (lam : NNReal) (x : ℝ) :
    soft_thresholding (lam : ℝ) x = |soft_thresholding (lam : ℝ) x| * Real.sign x := by
  -- Rewrite both sides to the same positive-part/sign normal form.
  calc
    soft_thresholding (lam : ℝ) x = (|x| - (lam : ℝ))⁺ * (((SignType.sign x : SignType) : ℝ)) := by
      simp [soft_thresholding_apply]
    _ = max (|x| - (lam : ℝ)) 0 * Real.sign x := by
      rw [signTypeSignCoe_eq_realSign]
      simp [posPart]
    _ = |soft_thresholding (lam : ℝ) x| * Real.sign x := by
      rw [← absSoftThresholding_eq_posPart_sub]

section

variable {ι : Type*} [Fintype ι]



/-- The weighted absolute-value penalty constrained to a coordinatewise symmetric box is the finite separable sum of scalar absolute-value box penalties. -/
theorem weighted_l1_box_penalty_eq_separableSum_absoluteValueBoxPenalty
    (ω : ι → NNReal) (α : ι → ENNReal) :
    weighted_l1_box_penalty ω α =
      PiLp.separableSum
        (fun i ↦ absoluteValueBoxPenalty (ω i) (α i)) := by
  classical
  funext x
  -- Split according to whether `x` lies in the symmetric box.
  by_cases hx : ∀ i, ENNReal.ofReal |x i| ≤ α i
  · have hsum :
        (((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal)) =
          ∑ i, (((ω i : ℝ) * |x i| : ℝ) : EReal) := by
      simpa using ereal_coe_sum (s := Finset.univ) (φ := fun i : ι ↦ (ω i : ℝ) * |x i|)
    have hbox :
        extendedIndicator {y : EuclideanSpace ℝ ι | ∀ i, ENNReal.ofReal |y i| ≤ α i} x = 0 :=
      extendedIndicator_of_mem hx
    have hcoord :
        ∀ i, extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α i} (x i) = 0 := by
      intro i
      exact extendedIndicator_of_mem (hx i)
    calc
      weighted_l1_box_penalty ω α x
          = (((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal)) := by
              rw [weighted_l1_box_penalty_apply, hbox, add_zero]
      _ = ∑ i, (((ω i : ℝ) * |x i| : ℝ) : EReal) := hsum
      _ = ∑ i, absoluteValueBoxPenalty (ω i) (α i) (x i) := by
            simp [absoluteValueBoxPenalty_apply, hcoord]
      _ = PiLp.separableSum (fun i ↦ absoluteValueBoxPenalty (ω i) (α i)) x := by
            rw [PiLp.separableSum_apply]
  · have hx' : ∃ i, ¬ ENNReal.ofReal |x i| ≤ α i := by
      simpa using hx
    rcases hx' with ⟨i, hi⟩
    have hbox :
        extendedIndicator {y : EuclideanSpace ℝ ι | ∀ i, ENNReal.ofReal |y i| ≤ α i} x = ⊤ :=
      extendedIndicator_of_not_mem hx
    have hterm_top :
        absoluteValueBoxPenalty (ω i) (α i) (x i) = ⊤ := by
      have hind_top :
          extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α i} (x i) = ⊤ :=
        extendedIndicator_of_not_mem hi
      calc
        absoluteValueBoxPenalty (ω i) (α i) (x i)
            = ((((ω i : ℝ) * |x i| : ℝ) : EReal) + ⊤) := by
                rw [absoluteValueBoxPenalty_apply, hind_top]
        _ = ⊤ := by
              rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot ((ω i : ℝ) * |x i|))]
    have hterm_ne_bot :
        ∀ j, absoluteValueBoxPenalty (ω j) (α j) (x j) ≠ ⊥ := by
      intro j
      by_cases hj : ENNReal.ofReal |x j| ≤ α j
      · have hind_zero :
            extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α j} (x j) = 0 :=
          extendedIndicator_of_mem hj
        calc
          absoluteValueBoxPenalty (ω j) (α j) (x j)
              = ((((ω j : ℝ) * |x j| : ℝ) : EReal) + 0) := by
                  rw [absoluteValueBoxPenalty_apply, hind_zero]
          _ ≠ ⊥ := by
                simpa using (EReal.coe_ne_bot ((ω j : ℝ) * |x j|))
      · have hind_top :
            extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α j} (x j) = ⊤ :=
          extendedIndicator_of_not_mem hj
        calc
          absoluteValueBoxPenalty (ω j) (α j) (x j)
              = ((((ω j : ℝ) * |x j| : ℝ) : EReal) + ⊤) := by
                  rw [absoluteValueBoxPenalty_apply, hind_top]
          _ ≠ ⊥ := by
                rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot ((ω j : ℝ) * |x j|))]
                simp
    have hrest_ne_bot :
        ((Finset.univ.erase i).sum
          (fun j ↦ absoluteValueBoxPenalty (ω j) (α j) (x j))) ≠ ⊥ := by
      exact finset_sum_ne_bot_of_forall_neBot
        (fun j (_ : ℝ) ↦ absoluteValueBoxPenalty (ω j) (α j) (x j))
        (Finset.univ.erase i) (fun j _ _ ↦ hterm_ne_bot j) 0
    calc
      weighted_l1_box_penalty ω α x = ⊤ := by
        rw [weighted_l1_box_penalty_apply, hbox, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      _ = ∑ j, absoluteValueBoxPenalty (ω j) (α j) (x j) := by
        symm
        rw [show
            (∑ j, absoluteValueBoxPenalty (ω j) (α j) (x j)) =
              absoluteValueBoxPenalty (ω i) (α i) (x i) +
                (Finset.univ.erase i).sum
                  (fun j ↦ absoluteValueBoxPenalty (ω j) (α j) (x j)) by
          symm
          exact Finset.add_sum_erase (s := Finset.univ) (a := i)
            (f := fun j ↦ absoluteValueBoxPenalty (ω j) (α j) (x j)) (Finset.mem_univ i)]
        rw [hterm_top, EReal.top_add_of_ne_bot hrest_ne_bot]
      _ = PiLp.separableSum (fun j ↦ absoluteValueBoxPenalty (ω j) (α j)) x := by
        rw [PiLp.separableSum_apply]

section

private theorem twoSidedSoftThreshold_apply_eq_scalar_box_display
    (ω : ι → NNReal) (α : ι → ENNReal) (x : EuclideanSpace ℝ ι) (i : ι) :
    𝓢[ω, α] x i =
      if α i = ⊤ then
        soft_thresholding (ω i : ℝ) (x i)
      else
        min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal * Real.sign (x i) := by
  -- Normalize the coordinate formula by separating the unbounded and clipped branches.
  by_cases hα : α i = ⊤
  · calc
      𝓢[ω, α] x i = |soft_thresholding (ω i : ℝ) (x i)| * Real.sign (x i) := by
        simp [twoSidedSoftThreshold_apply, hα]
      _ = soft_thresholding (ω i : ℝ) (x i) := by
        rw [(softThresholding_eq_abs_mul_realSign (ω i) (x i)).symm]
      _ = if α i = ⊤ then
            soft_thresholding (ω i : ℝ) (x i)
          else
            min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal * Real.sign (x i) := by
        simp [hα]
  · calc
      𝓢[ω, α] x i =
          (((Set.projIcc 0 (α i).toReal (by positivity) |soft_thresholding (ω i : ℝ) (x i)| :
              Set.Icc 0 (α i).toReal) : ℝ) * Real.sign (x i)) := by
        simp [twoSidedSoftThreshold_apply, hα]
      _ = min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal * Real.sign (x i) := by
        congr 1
        rw [Set.coe_projIcc]
        have hclip_nonneg : 0 ≤ min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal := by
          exact le_min (abs_nonneg _) ENNReal.toReal_nonneg
        rw [min_comm]
        rw [max_eq_right hclip_nonneg]
      _ = if α i = ⊤ then
            soft_thresholding (ω i : ℝ) (x i)
          else
            min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal * Real.sign (x i) := by
        simp [hα]

private theorem prox_coordinate_truncated_linear_penalty_comp_abs_eq_singleton
    (ω : ι → NNReal) (α : ι → ENNReal) (x : EuclideanSpace ℝ ι) (i : ι) :
    prox[truncated_linear_penalty (ω i) (α i) ∘ abs] (x i) =
      {𝓢[ω, α] x i} := by
  calc
    prox[truncated_linear_penalty (ω i) (α i) ∘ abs] (x i)
        = prox[absoluteValueBoxPenalty (ω i) (α i)] (x i) := by
            simp [truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty]
    _ = {if α i = ⊤ then
           soft_thresholding (ω i : ℝ) (x i)
         else
           min |soft_thresholding (ω i : ℝ) (x i)| (α i).toReal * Real.sign (x i)} := by
            simpa using prox_absolute_value_box_penalty_eq_singleton (ω i) (α i) (x i)
    _ = {𝓢[ω, α] x i} := by
            rw [← twoSidedSoftThreshold_apply_eq_scalar_box_display ω α x i]

end

/-- The proximal set of the weighted absolute-value penalty on a coordinatewise symmetric box is the singleton containing the coordinatewise two-sided soft-thresholding point. -/
theorem prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold
    (ω : ι → NNReal) (α : ι → ENNReal) (x : EuclideanSpace ℝ ι) :
    prox[weighted_l1_box_penalty ω α] x =
      {𝓢[ω, α] x} := by
  have hf_proper :
      ∀ i, IsProperExtendedRealFunction (absoluteValueBoxPenalty (ω i) (α i)) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro t
      by_cases ht : ENNReal.ofReal |t| ≤ α i
      · have hind_zero :
            extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α i} t = 0 :=
          extendedIndicator_of_mem ht
        calc
          absoluteValueBoxPenalty (ω i) (α i) t
              = ((((ω i : ℝ) * |t| : ℝ) : EReal) + 0) := by
                  rw [absoluteValueBoxPenalty_apply, hind_zero]
          _ ≠ ⊥ := by
                simpa using (EReal.coe_ne_bot ((ω i : ℝ) * |t|))
      · have hind_top :
            extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α i} t = ⊤ :=
          extendedIndicator_of_not_mem ht
        calc
          absoluteValueBoxPenalty (ω i) (α i) t
              = ((((ω i : ℝ) * |t| : ℝ) : EReal) + ⊤) := by
                  rw [absoluteValueBoxPenalty_apply, hind_top]
          _ ≠ ⊥ := by
                rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot ((ω i : ℝ) * |t|))]
                simp
    · refine ⟨0, ?_⟩
      rw [mem_effective_domain]
      simp [absoluteValueBoxPenalty_apply]
  -- Rewrite the penalty into the canonical separable owner and solve
  -- Solve coordinatewise with the scalar absolute-value box formula.
  rw [weighted_l1_box_penalty_eq_separableSum_absoluteValueBoxPenalty]
  exact
    (prox_separableSum_eq_singleton_iff_coordinatewise
      (fun i ↦ absoluteValueBoxPenalty (ω i) (α i))
      hf_proper
      x
      (𝓢[ω, α] x)).2
      (fun i ↦ by
        simpa [truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty] using
          prox_coordinate_truncated_linear_penalty_comp_abs_eq_singleton ω α x i)

end


variable {ι : Type*} [Fintype ι]

lemma smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos
    (ω : ι → NNReal) (α : ι → ENNReal) (lam : NNReal) (hlam : 0 < lam) :
    ((lam : EReal) • weighted_l1_box_penalty ω α) =
      weighted_l1_box_penalty (fun i ↦ lam * ω i) α := by
  funext y
  -- Separate the finite-box and outside-box cases so the indicator term can be simplified
  -- deterministically.
  rw [Pi.smul_apply, smul_eq_mul, weighted_l1_box_penalty_apply, weighted_l1_box_penalty_apply]
  by_cases hy : ∀ i, ENNReal.ofReal |y i| ≤ α i
  · have hsum_real :
        (lam : ℝ) * (∑ i, (ω i : ℝ) * |y i|) =
          ∑ i, (((lam * ω i : NNReal) : ℝ) * |y i|) := by
        simp [Finset.mul_sum, mul_assoc]
    simp [extendedIndicator, hy]
    simpa [EReal.coe_mul] using!
      congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hsum_real
  · simp [extendedIndicator, hy]
    simpa using! EReal.coe_mul_top_of_pos (show 0 < (lam : ℝ) by exact_mod_cast hlam)


noncomputable section

variable (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ)
-- Local declaration justification (source-local notation): retain the established EuclideanSpace abbreviation used by the source-facing formulas.
local notation "E" => EuclideanSpace ℝ ι

/-- The explicit root function `φ(λ) = ωᵀ |S_{λω, α}(x)| - β` governing the active branch of the
weighted-box projection formula. Its domain is `NNReal`, so the nonnegativity of the multiplier
is built into the owner rather than carried as a separate hypothesis. At `λ = 0`, this owner is
the weighted `ℓ¹` value of the box-clipped point `S_{0, α}(x)`, not the generic scaled residual
evaluated at `0`. -/
def weightedL1BoxProjectionRootFunction
    (x : E) : NNReal → ℝ :=
  fun lam ↦ (∑ i, (ω i : ℝ) * |𝓢[(fun i ↦ lam * ω i), α] x i|) - β

section

variable (x : E)

/-- The root function used by the projection statements is
`φ(λ) = ωᵀ |S_{λω, α}(x)| - β`. -/
-- Local declaration justification (source-local notation): keep the textbook root and constraint symbols local to this proof section.
local notation "φ" => weightedL1BoxProjectionRootFunction ω α β x
-- Local declaration justification (source-local notation): keep the textbook root and constraint symbols local to this proof section.
local notation "C" => weighted_l1_box_constraint_set ω α β

-- Proof sketch: rewrite the weighted-box constraint set as the `β`-sublevel set of
-- `weighted_l1_box_penalty ω α` using
-- `weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty`. For `λ > 0`, specialize
-- the generic level-set residual from Theorem 6.30 and identify its scaled proximal singleton
-- using Example 6.23 applied to the scaled weight family `fun i ↦ lam * ω i`. The excluded
-- endpoint `λ = 0` is handled separately by projection onto `effective_domain
-- (weighted_l1_box_penalty ω α)`.
namespace WeightedL1Box

/-- On the positive-multiplier branch, the explicit root function agrees with the generic
level-set residual for the weighted box penalty owner. -/
theorem root_eq_residual_of_pos
    (x : E) (lam : NNReal) (hlam : 0 < lam) :
    level_set_projection_residual (weighted_l1_box_penalty ω α) β x lam =
      (weightedL1BoxProjectionRootFunction ω α β x lam : EReal) := by
  let y : E := 𝓢[(fun i ↦ lam * ω i), α] x
  have hscaled :
      ((lam : EReal) • weighted_l1_box_penalty ω α) =
        weighted_l1_box_penalty (fun i ↦ lam * ω i) α :=
    smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos (ω := ω) (α := α) lam hlam
  have hprox :
      prox[((lam : EReal) • weighted_l1_box_penalty ω α)] x = {y} := by
    -- The positive scaling turns the prox problem into Example 6.23 with scaled weights.
    simpa [hscaled, y] using
      prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold
        (ω := fun i ↦ lam * ω i) (α := α) (x := x)
  have hy_eff : y ∈ effective_domain (weighted_l1_box_penalty ω α) := by
    -- The thresholded point remains in the box, so the indicator part vanishes there.
    rw [mem_effective_domain_weighted_l1_box_penalty_iff]
    exact twoSidedSoftThreshold_mem_effective_box
      (ω := fun i ↦ lam * ω i) (α := α) (x := x)
  calc
    level_set_projection_residual (weighted_l1_box_penalty ω α) β x lam =
        weighted_l1_box_penalty ω α y - β := by
          simpa [y] using
            level_set_projection_residual_eq_of_scaled_prox_eq_singleton
              (weighted_l1_box_penalty ω α) β x (lam : ℝ) y hprox
    _ = (((∑ i, (ω i : ℝ) * |y i| : ℝ) - β : ℝ) : EReal) := by
      rw [weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain
        (ω := ω) (α := α) hy_eff]
      simp [EReal.coe_sub]
    _ = (weightedL1BoxProjectionRootFunction ω α β x lam : EReal) := by
      simp [weightedL1BoxProjectionRootFunction, y]

end WeightedL1Box

-- Proof sketch: use the coordinatewise clipped-radius formula to see that each
-- `|S_{λω, α}(x)_i|` is antitone in `λ`, then sum with nonnegative weights.
/-- The root function `λ ↦ ωᵀ |S_{λω, α}(x)| - β` is nonincreasing on the positive multipliers. -/
theorem weightedL1BoxProjectionRootFunction_antitoneOn_pos
    (x : E)
    : AntitoneOn (weightedL1BoxProjectionRootFunction ω α β x) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  -- Sum the coordinatewise antitone inequalities with the nonnegative weights.
  have hsum :
      ∑ i, (ω i : ℝ) * |𝓢[(fun j ↦ lam₂ * ω j), α] x i| ≤
        ∑ i, (ω i : ℝ) * |𝓢[(fun j ↦ lam₁ * ω j), α] x i| := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hcoord :=
      abs_twoSidedSoftThreshold_apply_antitone (ω := ω) (α := α) (x := x) (i := i) hle
    have hω : 0 ≤ (ω i : ℝ) := by
      exact_mod_cast (ω i).2
    exact mul_le_mul_of_nonneg_left hcoord hω
  simpa [weightedL1BoxProjectionRootFunction] using sub_le_sub_right hsum β

-- Proof sketch: the same coordinatewise monotonicity argument used on `(0, ∞)` also handles
-- the endpoint `0`, since the magnitudes `|S_{λω, α}(x)_i|` remain antitone for all
-- `λ ≥ 0`.
/-- The root function `λ ↦ ωᵀ |S_{λω, α}(x)| - β` is nonincreasing. -/
theorem weightedL1BoxProjectionRootFunction_antitone
    (x : E)
    : Antitone (weightedL1BoxProjectionRootFunction ω α β x) := by
  intro lam₁ lam₂ hle
  -- The coordinatewise clipped-radius comparison works on all `NNReal`, including `λ = 0`.
  have hsum :
      ∑ i, (ω i : ℝ) * |𝓢[(fun j ↦ lam₂ * ω j), α] x i| ≤
        ∑ i, (ω i : ℝ) * |𝓢[(fun j ↦ lam₁ * ω j), α] x i| := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hcoord :=
      abs_twoSidedSoftThreshold_apply_antitone (ω := ω) (α := α) (x := x) (i := i) hle
    have hω : 0 ≤ (ω i : ℝ) := by
      exact_mod_cast (ω i).2
    exact mul_le_mul_of_nonneg_left hcoord hω
  simpa [weightedL1BoxProjectionRootFunction] using sub_le_sub_right hsum β

-- Proof sketch: let `y = 𝓢[(fun _ ↦ 0), α] x`. Then `y` is the projection of `x` onto
-- `effective_domain (weighted_l1_box_penalty ω α)`, i.e. onto the symmetric box. The hypothesis
-- `φ 0 ≤ 0` says exactly that this box projection already lies in `C`, so Theorem 6.30(1)
-- identifies the projection onto `C` with the projection onto
-- `effective_domain (weighted_l1_box_penalty ω α)`.
namespace WeightedL1Box

/-- If the residual at `λ = 0` is nonpositive, then the clipped box projection already satisfies
the weighted `ℓ¹` constraint and is the unique projected point. -/
theorem projection_eq_singleton_of_residual_nonpos
    (x : E) (hres : weightedL1BoxProjectionRootFunction ω α β x 0 ≤ 0) :
    P[C] x =
      {𝓢[(fun _ ↦ 0), α] x} := by
  let y : E := 𝓢[(fun _ ↦ 0), α] x
  have hproper :
      IsProperExtendedRealFunction (weighted_l1_box_penalty ω α) :=
    (weighted_l1_box_penalty_proper_closed_convex (ω := ω) (α := α)).1
  have hdom_nonempty :
      (effective_domain (weighted_l1_box_penalty ω α)).Nonempty :=
    hproper.effective_domain_nonempty
  have hproj_eff :
      P[effective_domain (weighted_l1_box_penalty ω α)] x = {y} := by
    -- At zero weights, Example 6.23 reduces the box prox to the ordinary box projection.
    calc
      P[effective_domain (weighted_l1_box_penalty ω α)] x =
          prox[extendedIndicator (effective_domain (weighted_l1_box_penalty ω α))] x := by
            symm
            exact prox_extendedIndicator_eq_projection_mapping
              (effective_domain (weighted_l1_box_penalty ω α)) hdom_nonempty x
      _ = prox[weighted_l1_box_penalty (fun _ ↦ (0 : NNReal)) α] x := by
            rw [zero_weights_eq_indicator_effective_domain
              (ω := ω) (α := α)]
      _ = {y} := by
            simpa [y] using
              prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold
                (ω := fun _ ↦ (0 : NNReal)) (α := α) (x := x)
  have hproj_nonempty : (P[effective_domain (weighted_l1_box_penalty ω α)] x).Nonempty := by
    rw [hproj_eff]
    exact Set.singleton_nonempty y
  have hy_eff : y ∈ effective_domain (weighted_l1_box_penalty ω α) := by
    -- The zero-threshold point is still in the box, so it belongs to the effective domain.
    rw [mem_effective_domain_weighted_l1_box_penalty_iff]
    exact twoSidedSoftThreshold_mem_effective_box
      (ω := fun _ ↦ (0 : NNReal)) (α := α) (x := x)
  have hy_sum_le :
      ∑ i, (ω i : ℝ) * |y i| ≤ β := by
    simpa [weightedL1BoxProjectionRootFunction, y] using hres
  have hy_sublevel :
      y ∈ (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal) := by
    -- The residual hypothesis says that the box projection already satisfies the weighted `ℓ¹`
    -- bound.
    change weighted_l1_box_penalty ω α y ≤ (β : EReal)
    rw [weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain
      (ω := ω) (α := α) hy_eff]
    exact_mod_cast hy_sum_le
  have hproj_sublevel :
      P[effective_domain (weighted_l1_box_penalty ω α)] x ⊆
        (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal) := by
    intro z hz
    rw [hproj_eff] at hz
    have hz' : z = y := by simpa using hz
    simpa [hz'] using hy_sublevel
  calc
    P[C] x = P[(weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal)] x := by
      rw [weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty]
    _ = P[effective_domain (weighted_l1_box_penalty ω α)] x := by
      exact projection_mapping_sublevel_eq_effective_domain
        (weighted_l1_box_penalty ω α) β x hproj_nonempty hproj_sublevel
    _ = {y} := hproj_eff

end WeightedL1Box

-- Proof sketch: if `φ 0 > 0`, then the clipped box projection violates the active weighted `ℓ¹`
-- constraint. If `φ lam = 0`, then `lam ≠ 0`, hence `0 < lam` in `NNReal`. The positive-branch
-- bridge `weightedL1BoxProjectionRootFunction_eq_level_set_projection_residual_of_pos` converts
-- the source-facing root equation to the generic residual equation from Theorem 6.30, and the
-- projected point is the thresholded point `S_{λω, α}(x)`.
/-- If the residual at `λ = 0` is positive and `λ` is a root of
`φ(λ) = ωᵀ |S_{λω, α}(x)| - β`, then `λ` is automatically positive and the set-valued projection
onto the weighted box-constrained set is the singleton `{S_{λω, α}(x)}`. Together with
`projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_residual_nonpos`, this gives
the textbook piecewise formula for `P_C(x)`. -/
theorem projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root
    (x : E) (lam : NNReal)
    (hactive : 0 < weightedL1BoxProjectionRootFunction ω α β x 0)
    (hroot : weightedL1BoxProjectionRootFunction ω α β x lam = 0) :
    P[C] x =
      {𝓢[(fun i ↦ lam * ω i), α] x} := by
  have hlam_ne : lam ≠ 0 := by
    intro hlam
    have hzero_root : weightedL1BoxProjectionRootFunction ω α β x 0 = 0 := by
      simpa [hlam] using hroot
    exact ne_of_gt hactive hzero_root
  have hlam : 0 < lam := lt_of_le_of_ne lam.2 (by simpa [eq_comm] using hlam_ne)
  let lamPos : PosReal := ⟨(lam : ℝ), by exact_mod_cast hlam⟩
  have hresidual :
      level_set_projection_residual (weighted_l1_box_penalty ω α) β x (lam : ℝ) = 0 := by
    calc
      level_set_projection_residual (weighted_l1_box_penalty ω α) β x lam =
          (weightedL1BoxProjectionRootFunction ω α β x lam : EReal) :=
            WeightedL1Box.root_eq_residual_of_pos
              (ω := ω) (α := α) (β := β) x lam hlam
      _ = 0 := by
        exact_mod_cast hroot
  rcases weighted_l1_box_penalty_proper_closed_convex (ω := ω) (α := α) with
    ⟨hf_proper, hf_closed, hf_convex⟩
  calc
    P[C] x = P[(weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal)] x := by
      rw [weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty]
    _ = prox[((lamPos : EReal) • weighted_l1_box_penalty ω α)] x := by
      exact projection_mapping_sublevel_eq_scaled_prox
        (weighted_l1_box_penalty ω α) β hf_proper hf_closed hf_convex x lamPos hresidual
    _ = prox[weighted_l1_box_penalty (fun i ↦ lam * ω i) α] x := by
      simpa [lamPos] using! congrArg (fun f : E → EReal ↦ prox[f] x)
        (smul_weighted_l1_box_penalty_eq_scaled_weights_of_pos
          (ω := ω) (α := α) lam hlam)
    _ = {𝓢[(fun i ↦ lam * ω i), α] x} := by
      simpa using
        prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold
          (ω := fun i ↦ lam * ω i) (α := α) (x := x)

-- Proof sketch: split on whether the clipped box projection already satisfies the weighted `ℓ¹`
-- constraint, detected by the sign of `φ 0`. In the feasible branch use
-- `projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_residual_nonpos`; otherwise
-- use `projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root` with the supplied
-- root of `φ`.
/-- The projection onto the weighted `ℓ¹`-plus-box set is given by the piecewise rule determined
by the root function `φ(λ) = ωᵀ |S_{λω, α}(x)| - β`. If `φ(0) ≤ 0`,
the clipped point `S_{0, α}(x)` is already feasible and is the projection. Otherwise, any
multiplier `λ` with `φ(λ) = 0` yields the active-constraint projection `S_{λω, α}(x)`. -/
theorem projection_mapping_weighted_l1_box_constraint_set_eq_singleton_piecewise
    (x : E) (lam : NNReal)
    (hroot : 0 < weightedL1BoxProjectionRootFunction ω α β x 0 →
      weightedL1BoxProjectionRootFunction ω α β x lam = 0) :
    P[C] x =
      {if weightedL1BoxProjectionRootFunction ω α β x 0 ≤ 0 then
        𝓢[(fun _ ↦ 0), α] x
      else
        𝓢[(fun i ↦ lam * ω i), α] x} := by
  by_cases hres : weightedL1BoxProjectionRootFunction ω α β x 0 ≤ 0
  · -- In the feasible branch, the box projection already lies in the weighted `ℓ¹` sublevel.
    simpa [hres] using
      WeightedL1Box.projection_eq_singleton_of_residual_nonpos
        (ω := ω) (α := α) (β := β) x hres
  · -- Otherwise the supplied root triggers the active branch of Theorem 6.30.
    have hactive : 0 < weightedL1BoxProjectionRootFunction ω α β x 0 := lt_of_not_ge hres
    simpa [hres] using
      projection_mapping_weighted_l1_box_constraint_set_eq_singleton_of_root
        (ω := ω) (α := α) (β := β) x lam hactive (hroot hactive)


end
