/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuadraticOverLinear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Calculus.Gradient.Coordinate
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The gradient image of a quadratic-over-linear function

On the open upper half-plane, the function `(s, t) ↦ s² / (4t)` is
differentiable and convex. Its gradient image is exactly the nonconvex
parabola `v = -u²`. Along the positive vertical axis the gradient stays
zero as the argument tends to the boundary point at the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public section

namespace ReasLib

/-- The open upper half-plane in `ℝ²`, written in coordinates `(ξ₁, ξ₂)`. -/
def openUpperHalfPlaneR2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 1}

/-- The parabola `ξ₂* = - (ξ₁*)²` in `ℝ²`. -/
def negativeParabolaR2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {xStar | xStar 1 = - (xStar 0) ^ 2}

/-- The differentiable convex function `f(ξ₁, ξ₂) = ξ₁² / (4 ξ₂)` on the open upper half-plane. -/
noncomputable def upperHalfPlaneQuadraticOverLinear (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 / (4 * x 1)

/-- The open upper half-plane is an open convex subset of `ℝ²`. -/
private lemma openUpperHalfPlane_isOpen_and_convex :
    IsOpen openUpperHalfPlaneR2 ∧ Convex ℝ openUpperHalfPlaneR2 := by
  constructor
  · -- The strict positivity condition on the second coordinate defines an open half-space.
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (e x) 1) :=
      (continuous_apply 1).comp e.continuous
    simpa [openUpperHalfPlaneR2, e] using isOpen_lt continuous_const hcont
  · -- Convex combinations preserve strict positivity of the second coordinate.
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y) 1
    have hx' : 0 < x 1 := hx
    have hy' : 0 < y 1 := hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by
        linarith
      simpa [Pi.smul_apply, Pi.add_apply, ha0, hb1] using hy'
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hax : 0 < a * x 1 := mul_pos ha_pos hx'
      have hby : 0 ≤ b * y 1 := mul_nonneg hb hy'.le
      have : 0 < a * x 1 + b * y 1 := add_pos_of_pos_of_nonneg hax hby
      simpa [Pi.smul_apply, Pi.add_apply] using this

/-- The quadratic-over-linear function is convex on the open upper
half-plane after the coordinate change `(ξ₁, ξ₂) ↦ (ξ₂, ξ₁ / √2)`. -/
private lemma convexOn_upperHalfPlaneQuadraticOverLinear :
    ConvexOn ℝ openUpperHalfPlaneR2 upperHalfPlaneQuadraticOverLinear := by
  rw [convexOn_iff_forall_pos]
  refine ⟨openUpperHalfPlane_isOpen_and_convex.2, ?_⟩
  intro x hx y hy a b ha hb hab
  let τ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z => ![z 1, z 0 / Real.sqrt 2]
  have hτx0 : τ x ∈ {z : Fin 2 → ℝ | 0 < z 0} := hx
  have hτy0 : τ y ∈ {z : Fin 2 → ℝ | 0 < z 0} := hy
  have hreal := convexOn_quadraticOverLinear_pos.2 hτx0 hτy0 ha.le hb.le hab
  have hτz0' : 0 < a * x 1 + b * y 1 := add_pos (mul_pos ha hx) (mul_pos hb hy)
  -- The coordinate change `τ (ξ₁, ξ₂) = (ξ₂, ξ₁ / √2)` turns the standard
  -- quadratic-over-linear formula into `ξ₁² / (4 ξ₂)`.
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by
    positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hleft :
      ((a • τ x + b • τ y) 1) ^ 2 / (2 * ((a • τ x + b • τ y) 0)) =
        upperHalfPlaneQuadraticOverLinear (a • x + b • y) := by
    change
      ((a * (x 0 / Real.sqrt 2) + b * (y 0 / Real.sqrt 2)) ^ 2 / (2 * (a * x 1 + b * y 1))) =
        (a * x 0 + b * y 0) ^ 2 / (4 * (a * x 1 + b * y 1))
    have hden : a * x 1 + b * y 1 ≠ 0 := ne_of_gt hτz0'
    field_simp [hsqrt2_ne, hden]
    rw [hsqrt2_sq]
    ring
  have hxeq :
      (τ x 1) ^ 2 / (2 * τ x 0) = upperHalfPlaneQuadraticOverLinear x := by
    change ((x 0 / Real.sqrt 2) ^ 2 / (2 * x 1)) = x 0 ^ 2 / (4 * x 1)
    have hden : x 1 ≠ 0 := ne_of_gt hx
    field_simp [hsqrt2_ne, hden]
    rw [hsqrt2_sq]
    ring
  have hyeq :
      (τ y 1) ^ 2 / (2 * τ y 0) = upperHalfPlaneQuadraticOverLinear y := by
    change ((y 0 / Real.sqrt 2) ^ 2 / (2 * y 1)) = y 0 ^ 2 / (4 * y 1)
    have hden : y 1 ≠ 0 := ne_of_gt hy
    field_simp [hsqrt2_ne, hden]
    rw [hsqrt2_sq]
    ring
  simpa only [hleft, hxeq, hyeq, smul_eq_mul] using hreal

/-- The coordinate gradient of `ξ ↦ ξ₁² / (4 ξ₂)` is explicit. -/
private lemma coordinateGradient_upperHalfPlaneQuadraticOverLinear
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ openUpperHalfPlaneR2) :
    euclideanGradientAt (fun ξ : Fin 2 → ℝ => ξ 0 ^ 2 / (4 * ξ 1))
        ((EuclideanSpace.equiv (Fin 2) ℝ) x) =
      ![x 0 / (2 * x 1), -(x 0 ^ 2 / (4 * x 1 ^ 2))] := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let g : (Fin 2 → ℝ) → ℝ := fun ξ => ξ 0 ^ 2 / (4 * ξ 1)
  have hx1 : 0 < x 1 := hx
  have hdiff : DifferentiableAt ℝ g (e x) := by
    -- The positive second coordinate keeps the denominator away from zero.
    dsimp only [g]
    have hden : 4 * (e x) 1 ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt hx1)
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_apply (𝕜 := ℝ) 0 (e x)).pow 2).fun_mul
      (((differentiableAt_apply (𝕜 := ℝ) 1 (e x)).const_mul 4).fun_inv hden)
  ext i
  fin_cases i
  · -- Along the first basis direction, only the numerator changes.
    change
      (fderiv ℝ g (e x)) (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)) =
        x 0 / (2 * x 1)
    have hline_from_fderiv :
        HasDerivAt
          (fun t : ℝ =>
            g (e x + t • Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          ((fderiv ℝ g (e x)) (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ))) 0 := by
      simpa [HasLineDerivAt, e, g] using
        (hdiff.hasFDerivAt.hasLineDerivAt
          (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
    have hline_explicit :
        HasDerivAt
          (fun t : ℝ =>
            g (e x + t • Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          (x 0 / (2 * x 1)) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
        simpa using (hasDerivAt_id 0).const_add (x 0)
      have hpow : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2) (2 * x 0) 0 := by
        simpa [two_mul, Pi.pow_def] using hbase.pow 2
      have hdiv : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2 / (4 * x 1)) ((2 * x 0) / (4 * x 1)) 0 := by
        exact hpow.div_const (4 * x 1)
      have hdiv' : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2 / (4 * x 1)) (x 0 / (2 * x 1)) 0 := by
        convert hdiv using 1
        field_simp [hx1.ne']
        ring
      simpa [g, e, Pi.add_apply, Pi.smul_apply] using hdiv'
    exact hline_from_fderiv.unique hline_explicit
  · -- Along the second basis direction, the denominator changes and contributes the negative term.
    change
      (fderiv ℝ g (e x)) (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)) =
        -(x 0 ^ 2 / (4 * x 1 ^ 2))
    have hline_from_fderiv :
        HasDerivAt
          (fun t : ℝ =>
            g (e x + t • Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          ((fderiv ℝ g (e x)) (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ))) 0 := by
      simpa [HasLineDerivAt, e, g] using
        (hdiff.hasFDerivAt.hasLineDerivAt
          (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
    have hline_explicit :
        HasDerivAt
          (fun t : ℝ =>
            g (e x + t • Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          (-(x 0 ^ 2 / (4 * x 1 ^ 2))) 0 := by
      have hnum : HasDerivAt (fun _t : ℝ => x 0 ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (x := 0) (c := x 0 ^ 2))
      have hden_base : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
        simpa using (hasDerivAt_id 0).const_add (x 1)
      have hden : HasDerivAt (fun t : ℝ => 4 * (x 1 + t)) 4 0 := by
        simpa [mul_add, add_comm, add_left_comm, add_assoc] using hden_base.const_mul (4 : ℝ)
      have hquot : HasDerivAt (fun t : ℝ => x 0 ^ 2 / (4 * (x 1 + t)))
          ((0 * (4 * (x 1 + 0)) - x 0 ^ 2 * 4) / (4 * (x 1 + 0)) ^ 2) 0 := by
        simpa [Pi.div_def] using hnum.div hden (by positivity)
      have hquot' : HasDerivAt (fun t : ℝ => x 0 ^ 2 / (4 * (x 1 + t)))
          (-(x 0 ^ 2 / (4 * x 1 ^ 2))) 0 := by
        convert hquot using 1
        field_simp [hx1.ne']
        ring
      simpa [g, e, Pi.add_apply, Pi.smul_apply] using hquot'
    exact hline_from_fderiv.unique hline_explicit

/-- On the open upper half-plane, the gradient is
`(ξ₁ / (2 ξ₂), - ξ₁² / (4 ξ₂²))`. -/

lemma hasGradientAt_upperHalfPlaneQuadraticOverLinear
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openUpperHalfPlaneR2) :
    HasGradientAt upperHalfPlaneQuadraticOverLinear
      ((EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm
        ![x 0 / (2 * x 1), -(x 0 ^ 2 / (4 * x 1 ^ 2))]) x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let fCoord : (Fin 2 → ℝ) → ℝ := fun ξ => ξ 0 ^ 2 / (4 * ξ 1)
  have hx1 : 0 < (e x) 1 := by
    simpa [e, openUpperHalfPlaneR2] using hx
  have hdiff : DifferentiableAt ℝ fCoord (e x) := by
    -- The positive second coordinate keeps the denominator away from zero.
    dsimp only [fCoord]
    have hden : 4 * (e x) 1 ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt hx1)
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_apply (𝕜 := ℝ) 0 (e x)).pow 2).fun_mul
      (((differentiableAt_apply (𝕜 := ℝ) 1 (e x)).const_mul 4).fun_inv hden)
  have hfderiv :
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) => fCoord (e z))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (e.symm (euclideanGradientAt fCoord (e x))))
        (e.symm (e x)) := by
    -- Transport the Fréchet derivative from coordinate space to Euclidean space.
    have hcomp := hdiff.hasFDerivAt.comp (e.symm (e x)) e.hasFDerivAt
    have hmap :
        (fderiv ℝ fCoord (e x)).comp e.toContinuousLinearMap =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (e.symm (euclideanGradientAt fCoord (e x))) := by
      ext z
      change (fderiv ℝ fCoord (e x)) (e z) =
        inner ℝ (e.symm (euclideanGradientAt fCoord (e x))) z
      rw [fderiv_apply_eq_dot_euclideanGradientAt]
      rw [show e z = z.ofLp by rfl]
      simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [Function.comp_def, hmap] using hcomp
  have hgradAt :
      HasGradientAt
        (fun z : EuclideanSpace ℝ (Fin 2) => fCoord (e z))
        (e.symm (euclideanGradientAt fCoord (e x)))
        (e.symm (e x)) :=
    (hasGradientAt_iff_hasFDerivAt).2 hfderiv
  have hcoord :
      euclideanGradientAt fCoord (e x) =
        ![x 0 / (2 * x 1), -(x 0 ^ 2 / (4 * x 1 ^ 2))] := by
    simpa [e, fCoord] using coordinateGradient_upperHalfPlaneQuadraticOverLinear x hx
  have hvec :
      e.symm (euclideanGradientAt fCoord (e x)) =
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![x 0 / (2 * x 1), -(x 0 ^ 2 / (4 * x 1 ^ 2))]) := by
    rw [hcoord]
  rw [hvec] at hgradAt
  -- Evaluating `euclideanGradientAt` on the two basis vectors gives the displayed formula.
  change HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2 / (4 * z 1)) _ _
  simpa [e, fCoord] using hgradAt

/-- The gradient image of the open upper half-plane is exactly the
negative parabola `ξ₂* = - (ξ₁*)²`. -/
lemma gradientImage_upperHalfPlaneQuadraticOverLinear :
    gradient upperHalfPlaneQuadraticOverLinear '' openUpperHalfPlaneR2 =
      negativeParabolaR2 := by
  ext xStar
  constructor
  · intro hxStar
    rcases hxStar with ⟨x, hx, rfl⟩
    have hgrad := (hasGradientAt_upperHalfPlaneQuadraticOverLinear hx).gradient
    have hx1_ne : x 1 ≠ 0 := ne_of_gt hx
    have hsq :
        x 0 ^ 2 / (4 * x 1 ^ 2) = (x 0 / (2 * x 1)) ^ 2 := by
      field_simp [pow_two, hx1_ne]
      ring
    -- The explicit gradient coordinates satisfy the parabola equation identically.
    change (gradient upperHalfPlaneQuadraticOverLinear x) 1 =
      -((gradient upperHalfPlaneQuadraticOverLinear x) 0) ^ 2
    rw [hgrad]
    rw [hsq]
    simp
  · intro hxStar
    let x : EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * xStar 0, 1])
    have hx : x ∈ openUpperHalfPlaneR2 := by
      -- The witness lies in the upper half-plane because its second coordinate is `1`.
      simp [x, openUpperHalfPlaneR2]
    refine ⟨x, hx, ?_⟩
    have hgrad := (hasGradientAt_upperHalfPlaneQuadraticOverLinear hx).gradient
    -- Evaluating the gradient at `(2 ξ₁*, 1)` recovers the prescribed parabola point.
    rw [hgrad]
    ext i <;> fin_cases i
    · simp [x]
    · have hxStar' : xStar 1 = - (xStar 0) ^ 2 := hxStar
      have hcalc : -((2 * xStar 0) ^ 2 / (4 * (1 : ℝ) ^ 2)) = -(xStar 0) ^ 2 := by
        ring
      simpa [x, hxStar'] using hcalc

/-- The vertical sequence `(0, 1/(i+1))` stays in the upper
half-plane, converges to the boundary point `0`, and its gradient norm is constantly zero. -/
private lemma exists_boundarySequence_gradient_not_tendsto_atTop :
    ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ i : ℕ, xSeq i ∈ openUpperHalfPlaneR2) ∧
      Filter.Tendsto xSeq Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier openUpperHalfPlaneR2 ∧
      ¬ Filter.Tendsto
          (fun i : ℕ =>
            ‖gradient upperHalfPlaneQuadraticOverLinear (xSeq i)‖)
          Filter.atTop Filter.atTop := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i => (e.symm ![0, 1 / ((i : ℝ) + 1)])
  refine ⟨xSeq, ?_, ?_, ?_, ?_⟩
  · intro i
    -- Every term has positive second coordinate.
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hinv : 0 < (1 : ℝ) / ((i : ℝ) + 1) := one_div_pos.mpr hi
    simpa [xSeq, e, openUpperHalfPlaneR2] using hinv
  · have h0 :
        Filter.Tendsto (fun i : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds
    have h1 :
        Filter.Tendsto (fun i : ℕ => (1 / ((i : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcoords :
        Filter.Tendsto (fun i : ℕ => (![0, 1 / ((i : ℝ) + 1)] : Fin 2 → ℝ))
          Filter.atTop (nhds 0) := by
      -- Coordinatewise convergence gives convergence of the coordinate vector.
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · simpa using h0
      · simpa using h1
    simpa [xSeq, e, Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp hcoords
  · have hxSeq_tendsto :
        Filter.Tendsto xSeq Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) := by
      have h0 :
          Filter.Tendsto (fun i : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds
      have h1 :
          Filter.Tendsto (fun i : ℕ => (1 / ((i : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcoords :
          Filter.Tendsto (fun i : ℕ => (![0, 1 / ((i : ℝ) + 1)] : Fin 2 → ℝ))
            Filter.atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro j
        fin_cases j
        · simpa using h0
        · simpa using h1
      simpa [xSeq, e, Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp hcoords
    have hclosure :
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure openUpperHalfPlaneR2 := by
      -- A limit of points in the set belongs to its closure.
      refine mem_closure_of_tendsto hxSeq_tendsto (Filter.Eventually.of_forall ?_)
      intro i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hinv : 0 < (1 : ℝ) / ((i : ℝ) + 1) := one_div_pos.mpr hi
      simpa [xSeq, e, openUpperHalfPlaneR2] using hinv
    have hcompl :
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (openUpperHalfPlaneR2ᶜ) := by
      -- The origin already lies in the complement because its second coordinate is not positive.
      exact subset_closure (by simp [openUpperHalfPlaneR2])
    -- Being in the closures of both the set and its complement characterizes the frontier.
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hclosure, hcompl⟩
  · have hxSeq_mem : ∀ i : ℕ, xSeq i ∈ openUpperHalfPlaneR2 := by
      intro i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hinv : 0 < (1 : ℝ) / ((i : ℝ) + 1) := one_div_pos.mpr hi
      simpa [xSeq, e, openUpperHalfPlaneR2] using hinv
    have hgrad_zero :
        ∀ i : ℕ, gradient upperHalfPlaneQuadraticOverLinear (xSeq i) = 0 := by
      intro i
      have hgrad := (hasGradientAt_upperHalfPlaneQuadraticOverLinear (hxSeq_mem i)).gradient
      have hi_ne : (xSeq i) 1 ≠ 0 := ne_of_gt (hxSeq_mem i)
      rw [hgrad]
      ext j <;> fin_cases j
      · simp [xSeq, e]
      · simp [xSeq, e, hi_ne]
    -- Along the vertical sequence the gradient vanishes identically, so its norm cannot tend to
    -- `+∞`.
    simpa [hgrad_zero] using
      (Filter.not_tendsto_const_atTop (x := (0 : ℝ)) (l := Filter.atTop))

/-- For the differentiable convex function
`f(ξ₁, ξ₂) = ξ₁² / (4 ξ₂)` on the open upper half-plane `C ⊆ ℝ²`, the Legendre conjugate domain
`D = ∇ f(C)` is the parabola `P = {(ξ₁*, ξ₂*) | ξ₂* = - (ξ₁*)²}`; this parabola is not convex,
and the gradient norm fails to diverge along a sequence approaching the origin. -/
theorem upperHalfPlaneQuadraticOverLinear_gradient_counterexample :
    IsOpen openUpperHalfPlaneR2 ∧
      Convex ℝ openUpperHalfPlaneR2 ∧
      ConvexOn ℝ openUpperHalfPlaneR2 upperHalfPlaneQuadraticOverLinear ∧
      DifferentiableOn ℝ upperHalfPlaneQuadraticOverLinear openUpperHalfPlaneR2 ∧
      gradient upperHalfPlaneQuadraticOverLinear '' openUpperHalfPlaneR2 =
        negativeParabolaR2 ∧
      ¬ Convex ℝ negativeParabolaR2 ∧
      ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
        (∀ i : ℕ, xSeq i ∈ openUpperHalfPlaneR2) ∧
        Filter.Tendsto xSeq Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier openUpperHalfPlaneR2 ∧
        ¬ Filter.Tendsto
            (fun i : ℕ =>
              ‖gradient upperHalfPlaneQuadraticOverLinear (xSeq i)‖)
            Filter.atTop Filter.atTop := by
  rcases openUpperHalfPlane_isOpen_and_convex with ⟨hOpen, hConvex⟩
  refine ⟨hOpen, hConvex, convexOn_upperHalfPlaneQuadraticOverLinear, ?_, ?_, ?_, ?_⟩
  · -- The explicit gradient formula gives differentiability at every point of the half-plane.
    intro x hx
    exact
      (hasGradientAt_upperHalfPlaneQuadraticOverLinear hx).differentiableAt.differentiableWithinAt
  · -- The Legendre gradient image is the negative parabola.
    exact gradientImage_upperHalfPlaneQuadraticOverLinear
  · intro hconv
    let u : EuclideanSpace ℝ (Fin 2) := ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1])
    let v : EuclideanSpace ℝ (Fin 2) := ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1])
    have hu : u ∈ negativeParabolaR2 := by
      simp [u, negativeParabolaR2]
    have hv : v ∈ negativeParabolaR2 := by
      simp [v, negativeParabolaR2]
    have hmid : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ negativeParabolaR2 := by
      -- Convexity would force the midpoint of two parabola points to remain on the parabola.
      exact hconv hu hv (by positivity) (by positivity) (by norm_num)
    -- But the midpoint is `(0, -1)`, which violates the equation `ξ₂* = -(ξ₁*)²`.
    simp [u, v, negativeParabolaR2] at hmid
  · -- The explicit vertical sequence exhibits failure of the boundary blow-up condition.
    exact exists_boundarySequence_gradient_not_tendsto_atTop

end ReasLib
