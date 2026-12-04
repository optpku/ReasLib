/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.UnitSquare
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Within-gradients on the unit square

The coordinate partials are the within Fréchet derivative applied to the
two coordinate vectors. They define the squared gradient magnitude and the
pointwise dot product of two gradients. The lemmas give the expansion and
derivative of the squared magnitude along a perturbation, establish
smoothness under suitable hypotheses, and identify the coordinate partials
with derivatives within horizontal and vertical slices.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

/-- The within-derivative of `f` in the first coordinate direction on the unit
square `[0,1] × [0,1]`. -/
@[expose]
def unitSquarePartialX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ fderivWithin ℝ f unitSquare p (1, 0)

/-- The defining formula for `unitSquarePartialX`. -/
theorem unitSquarePartialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquarePartialX f p = fderivWithin ℝ f unitSquare p (1, 0) := by
  -- This is the exposed definition of the first within-partial derivative.
  rfl

/-- The within-derivative of `f` in the second coordinate direction on the unit
square `[0,1] × [0,1]`. -/
@[expose]
def unitSquarePartialY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ fderivWithin ℝ f unitSquare p (0, 1)

/-- The defining formula for `unitSquarePartialY`. -/
theorem unitSquarePartialY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquarePartialY f p = fderivWithin ℝ f unitSquare p (0, 1) := by
  -- This is the exposed definition of the second within-partial derivative.
  rfl

/-- The squared gradient magnitude `|∇f|²` on the unit square, expressed
through the named within-partial derivatives. -/
@[expose]
def unitSquareGradientSq (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ unitSquarePartialX f p ^ 2 + unitSquarePartialY f p ^ 2

/-- The defining formula for `unitSquareGradientSq`. -/
theorem unitSquareGradientSq_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquareGradientSq f p = unitSquarePartialX f p ^ 2 + unitSquarePartialY f p ^ 2 := by
  -- Unfold the named squared-gradient integrand.
  rfl

/-- The pointwise gradient pairing `∇fᵀ ∇h` on the unit square, expressed
through the named within-partial derivatives. -/
@[expose]
def unitSquareGradientDot (f h : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ unitSquarePartialX f p * unitSquarePartialX h p +
    unitSquarePartialY f p * unitSquarePartialY h p

/-- The defining formula for `unitSquareGradientDot`. -/
theorem unitSquareGradientDot_def (f h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquareGradientDot f h p =
      unitSquarePartialX f p * unitSquarePartialX h p +
        unitSquarePartialY f p * unitSquarePartialY h p := by
  -- Unfold the named pointwise gradient pairing.
  rfl

/-- For smooth functions on the unit square, the first within-partial is affine along
`f + τ • h`. -/
lemma unitSquarePartialX_add_smul
    (f h : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare)
    (hp : p ∈ unitSquare) :
    unitSquarePartialX (f + τ • h) p = unitSquarePartialX f p + τ * unitSquarePartialX h p := by
  have hUnique : UniqueDiffWithinAt ℝ unitSquare p := unitSquare_uniqueDiffOn p hp
  have hfdiff : DifferentiableWithinAt ℝ f unitSquare p :=
    (hf.differentiableOn (by simp)) p hp
  have hhdiff : DifferentiableWithinAt ℝ h unitSquare p :=
    (hh.differentiableOn (by simp)) p hp
  -- Rewrite the within-derivative of the line `f + τ • h` using linearity.
  simp only [unitSquarePartialX]
  rw [fderivWithin_add hUnique hfdiff (hhdiff.const_smul τ)]
  rw [fderivWithin_const_smul_field τ hUnique]
  simp

/-- For smooth functions on the unit square, the second within-partial is affine along
`f + τ • h`. -/
lemma unitSquarePartialY_add_smul
    (f h : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare)
    (hp : p ∈ unitSquare) :
    unitSquarePartialY (f + τ • h) p = unitSquarePartialY f p + τ * unitSquarePartialY h p := by
  have hUnique : UniqueDiffWithinAt ℝ unitSquare p := unitSquare_uniqueDiffOn p hp
  have hfdiff : DifferentiableWithinAt ℝ f unitSquare p :=
    (hf.differentiableOn (by simp)) p hp
  have hhdiff : DifferentiableWithinAt ℝ h unitSquare p :=
    (hh.differentiableOn (by simp)) p hp
  -- Rewrite the within-derivative of the line `f + τ • h` using linearity.
  simp only [unitSquarePartialY]
  rw [fderivWithin_add hUnique hfdiff (hhdiff.const_smul τ)]
  rw [fderivWithin_const_smul_field τ hUnique]
  simp

/-- The squared within-gradient of `f + τ • h` is quadratic in `τ` on the unit square
when `f` and `h` are smooth there. -/
lemma unitSquareGradientSq_add_smul
    (f h : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare)
    (hp : p ∈ unitSquare) :
    unitSquareGradientSq (f + τ • h) p =
      unitSquareGradientSq f p + 2 * τ * unitSquareGradientDot f h p +
        τ ^ 2 * unitSquareGradientSq h p := by
  -- Expand the named gradient pieces and collect coefficients in `τ`.
  rw [unitSquareGradientSq, unitSquareGradientSq, unitSquareGradientDot, unitSquareGradientSq]
  rw [unitSquarePartialX_add_smul f h τ p hf hh hp, unitSquarePartialY_add_smul f h τ p hf hh hp]
  ring

/-- For smooth functions on the unit square, the within-gradient pairing of
`f + τ • h` with `h` is affine in `τ`. -/
lemma unitSquareGradientDot_add_smul_left
    (f h : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare)
    (hp : p ∈ unitSquare) :
    unitSquareGradientDot (f + τ • h) h p =
      unitSquareGradientDot f h p + τ * unitSquareGradientSq h p := by
  -- Expand the named gradient pieces and keep only the first-factor linear terms.
  rw [unitSquareGradientDot, unitSquareGradientDot, unitSquareGradientSq]
  rw [unitSquarePartialX_add_smul f h τ p hf hh hp, unitSquarePartialY_add_smul f h τ p hf hh hp]
  ring

/-- Along the line `f + τ • h`, the squared-gradient
integrand has the expected scalar derivative. -/
lemma hasDerivAt_unitSquareGradientSq_add_smul
    (f h : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare)
    (hp : p ∈ unitSquare) :
    HasDerivAt (fun s : ℝ ↦ unitSquareGradientSq (f + s • h) p)
      (2 * unitSquareGradientDot (f + τ • h) h p) τ := by
  -- Rewrite the squared-gradient integrand as a scalar quadratic in `s`.
  have hpoly :
      (fun s : ℝ ↦ unitSquareGradientSq (f + s • h) p) =
        fun s : ℝ ↦
          unitSquareGradientSq f p + (2 * unitSquareGradientDot f h p) * s +
            unitSquareGradientSq h p * s ^ 2 := by
    funext s
    rw [unitSquareGradientSq_add_smul f h s p hf hh hp]
    ring
  rw [hpoly]
  -- Differentiate the polynomial term-by-term and normalize the answer.
  have hconst : HasDerivAt (fun s : ℝ ↦ unitSquareGradientSq f p) 0 τ :=
    hasDerivAt_const τ (unitSquareGradientSq f p)
  have hlinear :
      HasDerivAt (fun s : ℝ ↦ (2 * unitSquareGradientDot f h p) * s)
        (2 * unitSquareGradientDot f h p) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * unitSquareGradientDot f h p)
  have hquadratic :
      HasDerivAt (fun s : ℝ ↦ unitSquareGradientSq h p * s ^ 2)
        (unitSquareGradientSq h p * (2 * τ)) τ := by
    have hsquare : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      simpa [two_mul] using hasDerivAt_pow 2 τ
    simpa [pow_two, two_mul] using hsquare.const_mul (unitSquareGradientSq h p)
  have hlinquad :
      HasDerivAt
        (fun s : ℝ ↦ (2 * unitSquareGradientDot f h p) * s + unitSquareGradientSq h p * s ^ 2)
        (2 * unitSquareGradientDot f h p + unitSquareGradientSq h p * (2 * τ)) τ :=
    hlinear.add hquadratic
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦
          unitSquareGradientSq f p +
            ((2 * unitSquareGradientDot f h p) * s + unitSquareGradientSq h p * s ^ 2))
        (2 * unitSquareGradientDot f h p + unitSquareGradientSq h p * (2 * τ)) τ :=
    hlinquad.const_add (unitSquareGradientSq f p)
  simpa [unitSquareGradientDot_add_smul_left f h τ p hf hh hp, two_mul, mul_add, add_assoc,
    mul_assoc, mul_left_comm, mul_comm] using hsum

/-- The first named unit-square partial remains smooth
on `unitSquare` when the original function is smooth there. -/
lemma unitSquarePartialX_contDiffOn
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f unitSquare) :
    ContDiffOn ℝ ⊤ (unitSquarePartialX f) unitSquare := by
  -- View the partial derivative as evaluation of the bundled within-derivative on
  -- the fixed first-coordinate direction.
  have hpair : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (p, ((1 : ℝ), (0 : ℝ)))) unitSquare := by
    fun_prop
  convert
    (contDiffOn_fderivWithin_apply (f := f) (s := unitSquare) (m := ⊤) hf unitSquare_uniqueDiffOn
      (by simp)).comp hpair (by intro p hp; exact ⟨hp, Set.mem_univ _⟩) using 1
  ext p
  rfl

/-- The second named unit-square partial remains smooth
on `unitSquare` when the original function is smooth there. -/
lemma unitSquarePartialY_contDiffOn
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f unitSquare) :
    ContDiffOn ℝ ⊤ (unitSquarePartialY f) unitSquare := by
  -- Evaluate the bundled within-derivative on the fixed second-coordinate direction.
  have hpair : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (p, ((0 : ℝ), (1 : ℝ)))) unitSquare := by
    fun_prop
  convert
    (contDiffOn_fderivWithin_apply (f := f) (s := unitSquare) (m := ⊤) hf unitSquare_uniqueDiffOn
      (by simp)).comp hpair (by intro p hp; exact ⟨hp, Set.mem_univ _⟩) using 1
  ext p
  rfl

/-- The squared-gradient density is smooth on the unit
square whenever `f` is. -/
lemma unitSquareGradientSq_contDiffOn
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f unitSquare) :
    ContDiffOn ℝ ⊤ (unitSquareGradientSq f) unitSquare := by
  -- Expand the definition and combine the smooth named partials.
  change ContDiffOn ℝ ⊤
    (fun p ↦ unitSquarePartialX f p ^ 2 + unitSquarePartialY f p ^ 2) unitSquare
  exact ContDiffOn.add (ContDiffOn.pow (unitSquarePartialX_contDiffOn f hf) 2)
    (ContDiffOn.pow (unitSquarePartialY_contDiffOn f hf) 2)

/-- The pointwise gradient pairing is smooth on the
unit square when both inputs are. -/
lemma unitSquareGradientDot_contDiffOn
    (f h : ℝ × ℝ → ℝ)
    (hf : ContDiffOn ℝ ⊤ f unitSquare)
    (hh : ContDiffOn ℝ ⊤ h unitSquare) :
    ContDiffOn ℝ ⊤ (unitSquareGradientDot f h) unitSquare := by
  -- Expand the pairing into products of the named partial derivatives.
  change ContDiffOn ℝ ⊤
    (fun p ↦
      unitSquarePartialX f p * unitSquarePartialX h p +
        unitSquarePartialY f p * unitSquarePartialY h p) unitSquare
  exact ContDiffOn.add
    (ContDiffOn.mul (unitSquarePartialX_contDiffOn f hf) (unitSquarePartialX_contDiffOn h hh))
    (ContDiffOn.mul (unitSquarePartialY_contDiffOn f hf) (unitSquarePartialY_contDiffOn h hh))

/-- Restricting a Fréchet derivative on `unitSquare`
to the horizontal slice `x' ↦ (x', y)` produces the expected one-variable
within-derivative. -/
lemma hasDerivWithinAt_xSlice
    {g : ℝ × ℝ → ℝ} {g' : (ℝ × ℝ) →L[ℝ] ℝ} {x y : ℝ}
    (hg : HasFDerivWithinAt g g' unitSquare (x, y))
    (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x' : ℝ ↦ g (x', y)) (g' (1, 0)) (Set.Icc (0 : ℝ) 1) x := by
  -- Compose the two-variable derivative with the affine horizontal embedding.
  have hpair : HasDerivWithinAt (fun x' : ℝ ↦ (x', y)) (1, 0) (Set.Icc (0 : ℝ) 1) x :=
    .prodMk (hasDerivWithinAt_id x (Set.Icc (0 : ℝ) 1))
      (hasDerivWithinAt_const x (Set.Icc (0 : ℝ) 1) y)
  change HasDerivWithinAt (g ∘ fun x' : ℝ ↦ (x', y)) (g' (1, 0)) (Set.Icc (0 : ℝ) 1) x
  exact hg.comp_hasDerivWithinAt x hpair (by
    intro t ht
    exact (mem_unitSquare (t, y)).2 ⟨ht, hy⟩)

/-- Restricting a Fréchet derivative on `unitSquare`
to the vertical slice `y' ↦ (x, y')` produces the expected one-variable
within-derivative. -/
lemma hasDerivWithinAt_ySlice
    {g : ℝ × ℝ → ℝ} {g' : (ℝ × ℝ) →L[ℝ] ℝ} {x y : ℝ}
    (hg : HasFDerivWithinAt g g' unitSquare (x, y))
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (_hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y' : ℝ ↦ g (x, y')) (g' (0, 1)) (Set.Icc (0 : ℝ) 1) y := by
  -- Compose the two-variable derivative with the affine vertical embedding.
  have hpair : HasDerivWithinAt (fun y' : ℝ ↦ (x, y')) (0, 1) (Set.Icc (0 : ℝ) 1) y :=
    .prodMk (hasDerivWithinAt_const y (Set.Icc (0 : ℝ) 1) x)
      (hasDerivWithinAt_id y (Set.Icc (0 : ℝ) 1))
  change HasDerivWithinAt (g ∘ fun y' : ℝ ↦ (x, y')) (g' (0, 1)) (Set.Icc (0 : ℝ) 1) y
  exact hg.comp_hasDerivWithinAt y hpair (by
    intro t ht
    exact (mem_unitSquare (x, t)).2 ⟨hx, ht⟩)

end VariationalRegularization
