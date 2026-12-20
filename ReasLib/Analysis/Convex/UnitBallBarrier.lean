/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Strong
public import ReasLib.Analysis.Convex.FunctionOn
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Negative square-root functions on unit balls

The closed-ball extension of `x ↦ -√(1 - ‖x‖²)` has value `+∞` off the
closed unit ball. The profile is `1`-strongly convex on that ball in a real
normed space. In the finite-dimensional setting, its Fenchel conjugate is
`y ↦ √(1 + ‖y‖_*²)`, where `‖y‖_*` is the dual norm.

The module also proves convexity on the open unit ball and convexity of the
extension by `+∞` at and beyond the boundary in real coordinate space.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 4 and 5.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/-- The extended-real-valued function equal to `-√(1 - ‖x‖²)` on the closed unit ball and `∞`
outside it. -/
public def negative_sqrt_one_sub_norm_sq_extension : E → EReal :=
  fun x ↦
    if ‖x‖ ≤ 1 then ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤

-- Proof sketch: unfold `negative_sqrt_one_sub_norm_sq_extension`; the statement is exactly its
-- defining conditional formula on the closed unit ball.
/-- Evaluating `negative_sqrt_one_sub_norm_sq_extension` returns `-√(1 - ‖x‖²)` on the closed unit
ball and `∞` outside it. -/
public theorem negative_sqrt_one_sub_norm_sq_extension_apply (x : E) :
    negative_sqrt_one_sub_norm_sq_extension x =
      if ‖x‖ ≤ 1 then ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤ :=
  rfl

/-- On the closed unit ball, `negative_sqrt_one_sub_norm_sq_extension` evaluates to
`-√(1 - ‖x‖²)`. -/
@[simp] public theorem negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one
    {x : E} (hx : ‖x‖ ≤ 1) :
    negative_sqrt_one_sub_norm_sq_extension x =
      ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  simp [negative_sqrt_one_sub_norm_sq_extension, hx]

/-- Outside the closed unit ball, `negative_sqrt_one_sub_norm_sq_extension` is `∞`. -/
@[simp] public theorem negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm
    {x : E} (hx : 1 < ‖x‖) :
    negative_sqrt_one_sub_norm_sq_extension x = ⊤ := by
  simp [negative_sqrt_one_sub_norm_sq_extension, not_le_of_gt hx]

/-- The negative square-root extension on the closed unit ball never takes the value `-∞`. -/
public theorem negative_sqrt_one_sub_norm_sq_extension_ne_bot (x : E) :
    (negative_sqrt_one_sub_norm_sq_extension : E → EReal) x ≠ ⊥ := by
  -- Split into the finite closed-ball branch and the exterior `∞` branch.
  by_cases hx : ‖x‖ ≤ 1
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one hx]
    exact EReal.coe_ne_bot _
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm (lt_of_not_ge hx)]
    simp

/-- A point belongs to the effective domain of the negative square-root extension exactly when
it belongs to the closed unit ball. -/
@[simp] public theorem mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension {x : E} :
    x ∈ effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) ↔
      x ∈ Metric.closedBall (0 : E) 1 := by
  rw [mem_effective_domain, mem_closedBall_zero_iff]
  by_cases hx : ‖x‖ ≤ 1
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one hx]
    simpa [hx] using (EReal.coe_lt_top (-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))))
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm (lt_of_not_ge hx)]
    simp [hx]

/-- The effective domain of the negative square-root extension is the closed unit ball. -/
public theorem effective_domain_negative_sqrt_one_sub_norm_sq_extension :
    effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) =
      Metric.closedBall (0 : E) 1 := by
  ext x
  exact mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension

end

/-- The shifted square-root profile `t ↦ -√(1 - t) - t / 2` is convex on `[0, 1]`. -/
private theorem ballPenShiftedProfile_convexOn :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) := by
  let oneSubAffine : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ
  have hsqrt :
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ Real.sqrt (1 - t)) := by
    have hsqrt_preimage :
        ConcaveOn ℝ (oneSubAffine ⁻¹' Set.Ici (0 : ℝ))
          (fun t : ℝ ↦ Real.sqrt (oneSubAffine t)) := by
      -- Compose the standard concavity of `sqrt` with the affine map `t ↦ 1 - t`.
      simpa [oneSubAffine] using!
        (Real.strictConcaveOn_sqrt.concaveOn.comp_affineMap oneSubAffine)
    have hsubset : Set.Icc (0 : ℝ) 1 ⊆ oneSubAffine ⁻¹' Set.Ici (0 : ℝ) := by
      intro t ht
      simpa [oneSubAffine] using sub_nonneg.mpr ht.2
    exact hsqrt_preimage.subset hsubset (convex_Icc (0 : ℝ) 1)
  have hhalfId :
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t / 2) := by
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by
      norm_num
    -- The linear part is affine, hence convex.
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      (convexOn_id (convex_Icc (0 : ℝ) 1)).smul hhalf_nonneg
  have hhalfIdConcave :
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t / 2) := by
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by
      norm_num
    -- The same affine function is concave as well.
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      (concaveOn_id (convex_Icc (0 : ℝ) 1)).smul hhalf_nonneg
  -- Negating the concave radical and subtracting the affine term yields a convex profile.
  simpa [sub_eq_add_neg] using! hsqrt.neg.add hhalfIdConcave.neg

/-- The shifted square-root profile `t ↦ -√(1 - t) - t / 2` is monotone on `[0, 1]`. -/
private theorem ballPenShiftedProfile_monotoneOn :
    MonotoneOn (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hsa_nonneg : 0 ≤ Real.sqrt (1 - a) - Real.sqrt (1 - b) := by
    apply sub_nonneg.mpr
    apply Real.sqrt_monotone
    linarith
  have hsqrt_sum_le_two : Real.sqrt (1 - a) + Real.sqrt (1 - b) ≤ 2 := by
    have hsa_le_one : Real.sqrt (1 - a) ≤ 1 := by
      exact (Real.sqrt_le_one).2 (sub_le_self 1 ha.1)
    have hsb_le_one : Real.sqrt (1 - b) ≤ 1 := by
      exact (Real.sqrt_le_one).2 (sub_le_self 1 hb.1)
    linarith
  have hsqrt_gap :
      (b - a) / 2 ≤ Real.sqrt (1 - a) - Real.sqrt (1 - b) := by
    have hfactor :
        b - a =
          (Real.sqrt (1 - a) - Real.sqrt (1 - b)) *
            (Real.sqrt (1 - a) + Real.sqrt (1 - b)) := by
      calc
        b - a = (1 - a) - (1 - b) := by ring
        _ = Real.sqrt (1 - a) ^ (2 : ℕ) - Real.sqrt (1 - b) ^ (2 : ℕ) := by
            rw [Real.sq_sqrt (sub_nonneg.mpr ha.2), Real.sq_sqrt (sub_nonneg.mpr hb.2)]
        _ = (Real.sqrt (1 - a) + Real.sqrt (1 - b)) *
              (Real.sqrt (1 - a) - Real.sqrt (1 - b)) := by
            rw [sq_sub_sq]
        _ = (Real.sqrt (1 - a) - Real.sqrt (1 - b)) *
              (Real.sqrt (1 - a) + Real.sqrt (1 - b)) := by
            ring
    have hmul :
        b - a ≤ (Real.sqrt (1 - a) - Real.sqrt (1 - b)) * 2 := by
      calc
        b - a =
            (Real.sqrt (1 - a) - Real.sqrt (1 - b)) *
              (Real.sqrt (1 - a) + Real.sqrt (1 - b)) := hfactor
        _ ≤ (Real.sqrt (1 - a) - Real.sqrt (1 - b)) * 2 := by
            gcongr
    nlinarith
  -- Rewrite the target inequality into the square-root gap estimate above.
  nlinarith

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `x ↦ -√(1 - ‖x‖²)` is `1`-strongly convex on the closed unit ball of a real
inner product space. -/
public theorem negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall :
    StrongConvexOn (Metric.closedBall (0 : E) 1) 1
      (fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  rw [strongConvexOn_iff_convex]
  let s : Set E := Metric.closedBall (0 : E) 1
  let shiftedBarrier : E → ℝ :=
    fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) - ‖x‖ ^ (2 : ℕ) / 2
  have hs : Convex ℝ s := convex_closedBall (0 : E) 1
  have hnormSq : ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ (2 : ℕ)) := by
    -- The squared norm is convex on every convex set.
    exact (convexOn_norm hs).pow (fun x hx ↦ norm_nonneg x) 2
  have hnormSq_mem :
      ∀ {x : E}, x ∈ s → ‖x‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [show s = Metric.closedBall (0 : E) 1 by rfl] at hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨by positivity, ?_⟩
    have hmul : ‖x‖ * ‖x‖ ≤ 1 * 1 := by
      gcongr
    simpa [pow_two] using hmul
  have hshifted : ConvexOn ℝ s shiftedBarrier := by
    refine ⟨hs, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy_mem : a • x + b • y ∈ s := hs hx hy ha hb hab
    have hxIcc : ‖x‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hx
    have hyIcc : ‖y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hy
    have hxyIcc : ‖a • x + b • y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hxy_mem
    have hcomboIcc :
        a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 :=
      ballPenShiftedProfile_convexOn.1 hxIcc hyIcc ha hb hab
    -- First control the norm-square of the midpoint, then apply scalar convexity of the profile.
    calc
      shiftedBarrier (a • x + b • y)
          = -Real.sqrt (1 - ‖a • x + b • y‖ ^ (2 : ℕ)) -
              ‖a • x + b • y‖ ^ (2 : ℕ) / 2 := by
              rfl
      _ ≤ -Real.sqrt (1 - (a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ))) -
            (a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ)) / 2 := by
            exact ballPenShiftedProfile_monotoneOn hxyIcc hcomboIcc (hnormSq.2 hx hy ha hb hab)
      _ ≤ a * (-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) - ‖x‖ ^ (2 : ℕ) / 2) +
            b * (-Real.sqrt (1 - ‖y‖ ^ (2 : ℕ)) - ‖y‖ ^ (2 : ℕ) / 2) := by
            exact ballPenShiftedProfile_convexOn.2 hxIcc hyIcc ha hb hab
      _ = a * shiftedBarrier x + b * shiftedBarrier y := by
            rfl
  -- Rewrite the shifted barrier back into the standard strong-convexity normal form.
  refine hshifted.congr ?_
  intro x hx
  simp [shiftedBarrier, sub_eq_add_neg, div_eq_mul_inv, mul_comm]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- On the closed unit ball, the Fenchel objective of the negative square-root barrier is the
coercion of the corresponding real-valued objective. -/
public lemma conjugateObjective_onClosedUnitBall (y : Module.Dual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) :
    ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) =
      (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal) := by
  -- On the finite branch, subtracting the negative radical is ordinary real subtraction in
  -- `EReal`.
  rw [negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one hx, ← EReal.coe_sub]
  simp [sub_eq_add_neg, add_comm]

/-- The unit-ball barrier objective attains the value
`√(‖y‖_*² + 1)` at some point of the closed unit ball. -/
public lemma unitBallBarrierAttainsTargetValue (y : Module.Dual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧
      (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal) =
        ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal) := by
  have hdual_nonneg : 0 ≤ dualNorm y := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg _
  by_cases hy0 : dualNorm y = 0
  · -- When `‖y‖_* = 0`, the origin already achieves the target value `1`.
    refine ⟨0, by simp, ?_⟩
    simp [hy0]
  · have hy_zero : 0 ≠ dualNorm y := by
      intro h
      exact hy0 h.symm
    have hypos : 0 < dualNorm y := lt_of_le_of_ne hdual_nonneg hy_zero
    obtain ⟨u, hu_norm, hu_dual⟩ := exists_unitDualNormWitnessOfPos y hypos
    let α : ℝ := dualNorm y / Real.sqrt (dualNorm y ^ (2 : ℕ) + 1)
    have hα_nonneg : 0 ≤ α := by
      dsimp [α]
      positivity
    have hα_le_one : α ≤ 1 := by
      -- The explicit optimizer radius lies in `[0, 1]`.
      dsimp [α]
      have hsqrt_pos : 0 < Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) := by
        apply Real.sqrt_pos.2
        positivity
      have hbound :
          dualNorm y ≤ Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) := by
        exact (Real.le_sqrt hdual_nonneg (by positivity)).2 (by nlinarith)
      exact (div_le_one hsqrt_pos).2 hbound
    let x : E := α • u
    refine ⟨x, ?_, ?_⟩
    · -- Scaling the unit witness by `α ∈ [0, 1]` keeps it inside the closed unit ball.
      dsimp [x]
      rw [norm_smul, hu_norm, Real.norm_of_nonneg hα_nonneg, mul_one]
      exact hα_le_one
    · -- The scalar optimizer identity finishes the value computation on the chosen witness.
      have hxnorm : ‖x‖ = α := by
        dsimp [x]
        rw [norm_smul, hu_norm, Real.norm_of_nonneg hα_nonneg, mul_one]
      have hyx : y x = α * dualNorm y := by
        dsimp [x, α]
        rw [map_smul, hu_dual, smul_eq_mul]
      have hscalar :
          α * dualNorm y + Real.sqrt (1 - α ^ (2 : ℕ)) =
            Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) := by
        dsimp [α]
        exact scalarBarrierObjective_eq_optimizer (dualNorm y)
      rw [hyx, hxnorm, hscalar]

/-- For the function equal to `-√(1 - ‖x‖²)` on the closed unit ball and `∞`
outside it, the Fenchel conjugate at a dual vector `y ∈ E*` is `√(‖y‖_*² + 1)`. -/
public theorem negative_sqrt_one_sub_norm_sq_extension_conjugate_eq
    (y : Module.Dual ℝ E) :
    conjugate_function negative_sqrt_one_sub_norm_sq_extension y =
      ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal) := by
  have hdual_nonneg : 0 ≤ dualNorm y := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg _
  rw [conjugate_function_apply]
  apply le_antisymm
  · -- Every point outside the unit ball contributes `⊥`, and every point inside is bounded by the
    -- scalar barrier inequality.
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ 1
    · change
        ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) ≤
          ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal)
      rw [conjugateObjective_onClosedUnitBall y hx]
      have hreal :
          y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) ≤
            Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) := by
        calc
          y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))
              ≤ dualNorm y * ‖x‖ + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) := by
                gcongr
                exact le_trans (le_abs_self _) (abs_apply_le_dual_norm_mul_norm y x)
          _ ≤ Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) := by
            simpa [mul_comm] using
              scalarBarrierObjective_le (dualNorm y) ‖x‖ hdual_nonneg (norm_nonneg x) hx
      simpa [← EReal.coe_add] using hreal
    · -- Outside the closed unit ball, the objective is `⊥`, so the upper bound is immediate.
      change
        ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) ≤
          ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal)
      rw [negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm (lt_of_not_ge hx)]
      simp
  · -- The explicit witness from the closed unit ball realizes the target value, so the supremum
    -- is at least that large.
    obtain ⟨x, hx, hvalue⟩ := unitBallBarrierAttainsTargetValue y
    refine le_sSup ?_
    refine ⟨x, ?_⟩
    change
      ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) =
        ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal)
    rw [conjugateObjective_onClosedUnitBall y hx]
    exact hvalue

end

/-- Convexity of `t ↦ -sqrt (1 - t)` on `(-∞, 1)`. -/
private lemma convexOn_neg_sqrt_one_sub :
    ConvexOn ℝ (Set.Iio (1 : ℝ)) (fun t => -Real.sqrt (1 - t)) := by
  have hconcave :
      ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => Real.sqrt t) :=
    (Real.strictConcaveOn_sqrt).concaveOn
  have hconv0 :
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => -Real.sqrt t) :=
    (neg_convexOn_iff).2 hconcave
  have hconvIic :
      ConvexOn ℝ (Set.Iic (1 : ℝ)) (fun t => -Real.sqrt (1 - t)) := by
    have h :
        ConvexOn ℝ (Set.Iic (1 : ℝ))
          ((fun t : ℝ => -Real.sqrt t) ∘ (AffineMap.lineMap (1 : ℝ) (0 : ℝ))) := by
      simpa [Set.preimage, Set.Ici, Set.Iic, AffineMap.lineMap_apply_ring] using
        (ConvexOn.comp_affineMap (g := AffineMap.lineMap (1 : ℝ) (0 : ℝ))
          (s := Set.Ici (0 : ℝ)) hconv0)
    refine h.congr ?_
    intro t ht
    simp [Function.comp, AffineMap.lineMap_apply_ring]
  exact hconvIic.subset Set.Iio_subset_Iic_self (convex_Iio (1 : ℝ))

/-- Monotonicity of `t ↦ -sqrt (1 - t)` on `(-∞, 1)`. -/
private lemma monotoneOn_neg_sqrt_one_sub :
    MonotoneOn (fun t => -Real.sqrt (1 - t)) (Set.Iio (1 : ℝ)) := by
  intro x hx y hy hxy
  have hle : 1 - y ≤ 1 - x := by linarith
  have hsqrt : Real.sqrt (1 - y) ≤ Real.sqrt (1 - x) :=
    Real.sqrt_le_sqrt hle
  linarith

/-- Convexity of `x ↦ -sqrt(1 - ‖x‖^2)` on the open unit ball. -/
theorem convexOn_neg_sqrt_one_sub_norm_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ {x : E | ‖x‖ < 1}
      (fun x => -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  classical
  set C : Set E := {x | ‖x‖ < 1} with hC
  set f : E → ℝ := fun x => ‖x‖ ^ (2 : ℕ) with hf
  set g : ℝ → ℝ := fun t => -Real.sqrt (1 - t) with hg
  have hconv_C : Convex ℝ C := by
    have hball : Convex ℝ (Metric.ball (0 : E) (1 : ℝ)) :=
      convex_ball (0 : E) (1 : ℝ)
    simpa [hC, Metric.ball, dist_eq_norm] using hball
  have hconv_f_univ : ConvexOn ℝ (Set.univ : Set E) f := by
    exact convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2
  have hconv_f : ConvexOn ℝ C f :=
    hconv_f_univ.subset (by intro x hx; exact Set.mem_univ x) hconv_C
  have hconv_g : ConvexOn ℝ (Set.Iio (1 : ℝ)) g := by
    simpa [hg] using (convexOn_neg_sqrt_one_sub)
  have hmono_g : MonotoneOn g (Set.Iio (1 : ℝ)) := by
    simpa [hg] using (monotoneOn_neg_sqrt_one_sub)
  refine ⟨hconv_C, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx_lt : ‖x‖ < 1 := by simpa [hC] using hx
  have hy_lt : ‖y‖ < 1 := by simpa [hC] using hy
  have hx_mem : f x ∈ Set.Iio (1 : ℝ) := by
    have hx' : ‖x‖ ^ (2 : ℕ) < (1 : ℝ) := by
      have h0 : 0 ≤ ‖x‖ := norm_nonneg _
      simpa using (pow_lt_one₀ (a := ‖x‖) h0 hx_lt (n := 2) (by decide))
    simpa [hf] using hx'
  have hy_mem : f y ∈ Set.Iio (1 : ℝ) := by
    have hy' : ‖y‖ ^ (2 : ℕ) < (1 : ℝ) := by
      have h0 : 0 ≤ ‖y‖ := norm_nonneg _
      simpa using (pow_lt_one₀ (a := ‖y‖) h0 hy_lt (n := 2) (by decide))
    simpa [hf] using hy'
  have hcomb_mem : a • f x + b • f y ∈ Set.Iio (1 : ℝ) :=
    (convex_Iio (1 : ℝ)) hx_mem hy_mem ha hb hab
  have hfa_le : f (a • x + b • y) ≤ a • f x + b • f y :=
    hconv_f.2 hx hy ha hb hab
  have hfa_mem : f (a • x + b • y) ∈ Set.Iio (1 : ℝ) := by
    have hcomb_lt : a • f x + b • f y < (1 : ℝ) := by
      simpa using hcomb_mem
    exact lt_of_le_of_lt hfa_le hcomb_lt
  have hmono_ineq : g (f (a • x + b • y)) ≤ g (a • f x + b • f y) :=
    hmono_g hfa_mem hcomb_mem hfa_le
  have hconv_ineq :
      g (a • f x + b • f y) ≤ a • g (f x) + b • g (f y) :=
    hconv_g.2 hx_mem hy_mem ha hb hab
  have hle := hmono_ineq.trans hconv_ineq
  simpa [hf, hg] using hle

/-- The profile `x ↦ -sqrt (1 - ‖x‖ ^ 2)`, extended by `⊤` for `‖x‖ ≥ 1`,
is convex on the real coordinate space. -/
theorem convexFunction_negativeSqrt_openUnitBall {n : Nat} :
    ConvexFunction (fun x : (Fin n → Real) =>
      if ‖x‖ < 1 then ((-Real.sqrt (1 - ‖x‖ ^ 2) : ℝ) : EReal) else (⊤ : EReal)) := by
  classical
  set C : Set (Fin n → ℝ) := {x | ‖x‖ < 1} with hC
  set g : (Fin n → ℝ) → ℝ := fun x => -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) with hg
  have hconv : ConvexOn ℝ C g := by
    simpa [hC, hg] using (convexOn_neg_sqrt_one_sub_norm_sq (E := Fin n → ℝ))
  have hconvFun :
      ConvexFunctionOn Set.univ (fun x : Fin n → ℝ =>
        if x ∈ C then (g x : EReal) else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top (C := C) (g := g) hconv
  simpa [ConvexFunction, hC, hg] using hconvFun
