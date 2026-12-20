/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.NNReal.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALM
public import ReasLib.Optimization.Problems.TwoBlockObjective
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import ReasLib.Analysis.Series.SummationByParts
import ReasLib.Optimization.Algorithms.ProximalGradient.WithTopDescent
import ReasLib.Optimization.Proximal.WithTop.Regularity

/-!
# Objective descent for PALM

Each proximal linearized block update decreases the objective by a term
proportional to the squared block displacement. The second update uses
the slice Lipschitz modulus at the newly updated first block. Proper block
costs make the objective finite from the first completed sweep onward.

Positive lower bounds on the moduli and multipliers greater than one give
uniform sufficient decrease. If the objective is bounded below, the squared
step norms are summable and the step norms tend to zero.
-/

public section

open scoped NNReal Topology

namespace PALM

/-- A legal PALM step satisfies additive descent with the actual slice moduli. The
second block uses the modulus at the updated first block, and the starting objective
may be `⊤`. -/
theorem step_objective_decrease {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
    {γ₁ γ₂ : ℝ} {s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
    (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
    (hStep : t ∈ step f g H L₁ L₂ γ₁ γ₂ s) :
    (((γ₁ - 1) * (L₁ s.2 : ℝ) / 2 * ‖t.1 - s.1‖ ^ 2 +
      (γ₂ - 1) * (L₂ t.1 : ℝ) / 2 * ‖t.2 - s.2‖ ^ 2 : ℝ) : WithTop ℝ) +
      objective f g H t ≤ objective f g H s := by
  obtain ⟨x, y⟩ := s
  obtain ⟨xNext, yNext⟩ := t
  -- Evaluate the second slice at the updated first block.
  obtain ⟨⟨hc, hx⟩, ⟨hd, hy⟩⟩ := (mem_step_iff f g H L₁ L₂ γ₁ γ₂ _ _).mp hStep
  have hxDrop := Moreau.prox_gradient_additive_decrease (hSliceX y).1 (hSliceX y).2 hc.ne' hx
  have hyDrop := Moreau.prox_gradient_additive_decrease (hSliceY xNext).1 (hSliceY xNext).2 hd.ne' hy
  have hScale (γ L : ℝ) : γ * L - L = (γ - 1) * L := by rw [sub_mul, one_mul]
  rw [hScale] at hxDrop hyDrop
  let ax : ℝ := (γ₁ - 1) * (L₁ y : ℝ) / 2 * ‖xNext - x‖ ^ 2
  let ay : ℝ := (γ₂ - 1) * (L₂ xNext : ℝ) / 2 * ‖yNext - y‖ ^ 2
  have hxMixed : (ax : WithTop ℝ) + objective f g H (xNext, y) ≤ objective f g H (x, y) := by
    -- Holding the second block fixed adds the same term to the first slice estimate.
    rw [objective_apply, objective_apply]
    simpa only [ax, add_assoc, add_left_comm, add_comm] using add_le_add_left hxDrop (g y)
  have hyMixed : (ay : WithTop ℝ) + objective f g H (xNext, yNext) ≤
      objective f g H (xNext, y) := by
    -- The first block is fixed, so the second estimate starts from the mixed point.
    rw [objective_apply, objective_apply]
    simpa only [ay, add_assoc, add_left_comm, add_comm] using add_le_add_left hyDrop (f xNext)
  calc
    ((ax + ay : ℝ) : WithTop ℝ) + objective f g H (xNext, yNext) =
        (ax : WithTop ℝ) + ((ay : WithTop ℝ) + objective f g H (xNext, yNext)) := ?_
    _ ≤ (ax : WithTop ℝ) + objective f g H (xNext, y) := add_le_add_right hyMixed _
    _ ≤ objective f g H (x, y) := hxMixed
  rw [WithTop.coe_add, add_assoc]

/-- Positive lower bounds for both moduli yield a positive common
coefficient when both PALM multipliers exceed one. -/
private lemma minScaledModuliPos {γ₁ γ₂ : ℝ} {lowerX lowerY : NNReal}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hx : 0 < lowerX) (hy : 0 < lowerY) :
    0 < min ((γ₁ - 1) * (lowerX : ℝ)) ((γ₂ - 1) * (lowerY : ℝ)) := by
  -- Each member of the minimum is the product of two positive reals.
  exact lt_min (mul_pos (sub_pos.mpr hγ₁) (NNReal.coe_pos.mpr hx))
    (mul_pos (sub_pos.mpr hγ₂) (NNReal.coe_pos.mpr hy))

section

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {lowerX upperX lowerY upperY : NNReal}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hLowerX : 0 < lowerX) (hLowerY : 0 < lowerY)
  (hModuliX : Set.range (fun k ↦ L₁ (z k).2) ⊆ Set.Icc lowerX upperX)
  (hModuliY : Set.range (fun k ↦ L₂ (z k).1) ⊆ Set.Icc lowerY upperY)
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ H s.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)

include hfProper hgProper hRun

/-- With proper block objectives, every positive PALM iterate has finite objective value,
even if the initial objective value is `⊤`. -/
theorem objective_lt_top_succ (k : ℕ) : objective f g H (z (k + 1)) < ⊤ := by
  -- Each proper proximal block has finite value at the successor; the coupling is real.
  have hStep := ((isRun_iff_step f g H L₁ L₂ γ₁ γ₂ s₀ z).mp hRun).2 k
  obtain ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ := (mem_step_iff f g H L₁ L₂ γ₁ γ₂ _ _).mp hStep
  rw [objective_apply f g H (z (k + 1)).1 (z (k + 1)).2]
  exact WithTop.add_lt_top.mpr
    ⟨WithTop.add_lt_top.mpr ⟨Moreau.value_lt_top_of_mem_prox hfProper hx, Moreau.value_lt_top_of_mem_prox hgProper hy⟩,
      WithTop.coe_lt_top _⟩

include hfLsc hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hLowerX hLowerY hModuliX hModuliY hJoint hγ₁ hγ₂

/-- Along a PALM run with positive lower bounds on the slice moduli and multipliers
above one, each objective drop bounds the squared ℓ² displacement times half the
minimum scaled lower modulus. The additive estimate also holds at an infinite start. -/
theorem sufficientDecrease (k : ℕ) :
    let ρ₁ : ℝ := min ((γ₁ - 1) * (lowerX : ℝ)) ((γ₂ - 1) * (lowerY : ℝ))
    WithTop.some ((ρ₁ / 2) * ‖WithLp.toLp 2 (z (k + 1) - z k)‖ ^ 2) +
      objective f g H (z (k + 1)) ≤ objective f g H (z k) := by
  intro ρ₁
  -- The two actual block coefficients bound the common coefficient from below.
  have hx := (hModuliX (Set.mem_range_self k)).1
  have hy := (hModuliY (Set.mem_range_self (k + 1))).1
  have hρx : ρ₁ ≤ (γ₁ - 1) * (L₁ (z k).2 : ℝ) :=
    (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hx) (sub_nonneg.mpr hγ₁.le))
  have hρy : ρ₁ ≤ (γ₂ - 1) * (L₂ (z (k + 1)).1 : ℝ) :=
    (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hy) (sub_nonneg.mpr hγ₂.le))
  have hPenalty : (ρ₁ / 2) * ‖WithLp.toLp 2 (z (k + 1) - z k)‖ ^ 2 ≤
      (γ₁ - 1) * (L₁ (z k).2 : ℝ) / 2 * ‖(z (k + 1)).1 - (z k).1‖ ^ 2 +
      (γ₂ - 1) * (L₂ (z (k + 1)).1 : ℝ) / 2 * ‖(z (k + 1)).2 - (z k).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρx zero_le_two) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρy zero_le_two) (sq_nonneg _))
  -- Lowering the penalty preserves the one-step energy inequality.
  have hStep := ((isRun_iff_step f g H L₁ L₂ γ₁ γ₂ s₀ z).mp hRun).2 k
  exact (add_le_add_left (WithTop.coe_le_coe.mpr hPenalty) _).trans
    (step_objective_decrease hSliceX hSliceY hStep)

/-- For a PALM run with positive lower bounds on the slice moduli and multipliers
above one, the extended-real objective values are nonincreasing. -/
theorem objectiveAntitone : Antitone (fun k : ℕ ↦ objective f g H (z k)) := by
  -- Each successor inequality follows by dropping its nonnegative penalty.
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hρ := minScaledModuliPos hγ₁ hγ₂ hLowerX hLowerY
  have hPenalty := mul_nonneg (div_nonneg hρ.le zero_le_two)
    (sq_nonneg ‖WithLp.toLp 2 (z (k + 1) - z k)‖)
  have hDrop := PALM.sufficientDecrease hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun k
  have hZero : (0 : WithTop ℝ) ≤ WithTop.some _ := WithTop.coe_le_coe.mpr hPenalty
  simpa only [zero_add] using (add_le_add_left hZero _).trans hDrop

/-- For a PALM run with proper block penalties, a bounded-below objective, positive
slice modulus lower bounds and multipliers above one, the squared ℓ² step norms
are summable starting with the step from `z 1` to `z 2`. -/
theorem summableStepSq :
    Summable (fun j : ℕ ↦ ‖WithLp.toLp 2 (z (j + 2) - z (j + 1))‖ ^ 2) := by
  -- Use a real energy on the tail: every iterate from `z 1` onward has finite value.
  have hFinite (j : ℕ) := (PALM.objective_lt_top_succ hfProper hgProper hRun j).ne
  let e (j : ℕ) := (objective f g H (z (j + 1))).untop (hFinite j)
  have he (j : ℕ) : (e j : WithTop ℝ) = objective f g H (z (j + 1)) := WithTop.coe_untop _ _
  have hLowerBound := hObjectiveBelow
  obtain ⟨b, hb⟩ := hLowerBound
  have hbFinite : b < ⊤ := (hb ⟨z 1, rfl⟩).trans_lt (objective_lt_top_succ hfProper hgProper hRun 0)
  obtain ⟨bReal, hbReal⟩ := WithTop.ne_top_iff_exists.mp hbFinite.ne
  have heBelow (j : ℕ) : bReal ≤ e j := by
    apply WithTop.coe_le_coe.mp
    rw [hbReal, he]
    exact hb ⟨z (j + 1), rfl⟩
  -- Transport the descent inequality to this real tail before telescoping.
  let ρ₁ := min ((γ₁ - 1) * (lowerX : ℝ)) ((γ₂ - 1) * (lowerY : ℝ))
  have hρ : 0 < ρ₁ / 2 := half_pos (minScaledModuliPos hγ₁ hγ₂ hLowerX hLowerY)
  refine (summable_mul_left_iff hρ.ne').mp ?_
  refine Real.summable_of_nonneg_of_le_sub heBelow
    (fun j ↦ mul_nonneg hρ.le (sq_nonneg _)) fun j ↦ ?_
  apply le_sub_iff_add_le.mpr
  have hDrop := PALM.sufficientDecrease hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun (j + 1)
  apply WithTop.coe_le_coe.mp
  rwa [WithTop.coe_add, he (j + 1), he j]

/-- Starting at index `1`, the sum of the two squared block step norms
equals the sum of the squared ℓ² step norms. -/
theorem tsumBlockStepSq :
    (∑' j : ℕ, (‖(z (j + 2)).1 - (z (j + 1)).1‖ ^ 2 + ‖(z (j + 2)).2 - (z (j + 1)).2‖ ^ 2)) =
      ∑' j : ℕ, ‖WithLp.toLp 2 (z (j + 2) - z (j + 1))‖ ^ 2 := by
  -- The ℓ² identity holds termwise in the series.
  refine tsum_congr fun j ↦ ?_
  symm
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub] using
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (z (j + 2) - z (j + 1)))

/-- For a PALM run with proper block penalties, a bounded-below objective, positive
slice modulus lower bounds and multipliers above one, the ℓ² norms of consecutive
steps tend to zero. -/
theorem tendstoStepNormZero :
    Filter.Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (z (k + 1) - z k)‖) Filter.atTop (𝓝 0) := by
  -- Restore the omitted first step, then take square roots of the squared-step limit.
  have hSq : Summable (fun k : ℕ ↦ ‖WithLp.toLp 2 (z (k + 1) - z k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (PALM.summableStepSq hfProper hfLsc hgProper hgLsc hH
      hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hModuliX hModuliY hJoint
      hγ₁ hγ₂ hRun)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hSq.tendsto_atTop_zero.sqrt

end

section

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ H s.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun in
/-- A PALM run with bounded moduli has vanishing ℓ² steps. -/
theorem tendsto_step_norm_zero_of_moduli_bounded :
    Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (z (k + 1) - z k)‖) Filter.atTop (𝓝 0) := by
  -- Recover the interval endpoints expected by the descent theorem.
  obtain ⟨_, _, hLowerX, hX⟩ := hModuliX
  obtain ⟨_, _, hLowerY, hY⟩ := hModuliY
  exact PALM.tendstoStepNormZero hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hX hY hJoint hγ₁ hγ₂ hRun

end

end PALM
