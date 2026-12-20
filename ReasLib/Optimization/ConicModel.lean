/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.AffineMap
public import ReasLib.Analysis.Matrix.QuadraticAffine

/-!
# Conic models

A conic model on a finite-dimensional Euclidean space divides a quadratic polynomial by the
square of an affine function. Its natural domain consists of the points where the affine
function is nonzero. `IsConicOn` expresses agreement with such a ratio on a specified set,
and the module proves that every function represented this way is smooth on that set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {ι : Type*} [Fintype ι]

namespace ConicModel

/-- The admissible domain of a conic ratio with affine denominator `a` consists of the
points where `a` does not vanish. -/
def domain (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | a x ≠ 0}

/-- A point belongs to the admissible domain of `a` exactly when `a x ≠ 0`. -/
theorem mem_domain_iff (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ domain a ↔ a x ≠ 0 :=
  Iff.rfl

/-- The ambient conic ratio is the quadratic polynomial `xᵀ A x + bᵀ x + c` divided by
the square of the affine map `a`. Its admissible domain is `domain a`. -/
def ratio (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  quadratic_affine_function_unscaled A b c x / (a x) ^ (2 : ℕ)

/-- Evaluating the conic ratio at `x` gives the quadratic numerator at `x` divided by
`(a x) ^ 2`. -/
theorem ratio_apply (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ ι) :
    ratio A b c a x = quadratic_affine_function_unscaled A b c x / (a x) ^ (2 : ℕ) :=
  rfl

/-- The conic ratio is smooth on the domain where its affine denominator is nonzero. -/
theorem contDiffOn_ratio (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) :
    ContDiffOn ℝ ⊤ (ratio A b c a) (domain a) := by
  have hquadratic : ContDiffOn ℝ ⊤ (quadratic_affine_function_unscaled A b c) (domain a) :=
    (quadratic_affine_function_unscaled_contDiff A b c).contDiffOn
  have haSq : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ (a x) ^ (2 : ℕ)) (domain a) :=
    (a.contDiff_of_finiteDimensional.pow 2).contDiffOn
  exact hquadratic.div haSq (fun x hx ↦ pow_ne_zero 2 ((mem_domain_iff a x).mp hx))

end ConicModel

/-- A function is conic on `s` when it agrees there with a quadratic polynomial divided by
the square of an affine map that is nonzero throughout `s`. -/
def IsConicOn (s : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ),
    s ⊆ ConicModel.domain a ∧ Set.EqOn f (ConicModel.ratio A b c a) s

/-- A conic function on `s` admits quadratic coefficients and an affine denominator
that is nonzero on `s` and whose squared-denominator ratio agrees with the function there. -/
theorem IsConicOn.exists_ratio {s : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsConicOn s f) :
    ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ),
      s ⊆ ConicModel.domain a ∧ Set.EqOn f (ConicModel.ratio A b c a) s :=
  hf

/-- The quadratic-over-affine ratio is conic on its natural admissible domain. -/
theorem ConicModel.isConicOn_domain (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ) :
    IsConicOn (domain a) (ratio A b c a) :=
  ⟨A, b, c, a, subset_rfl, fun _ _ ↦ rfl⟩

/-- A function that is conic on `s` is smooth on `s`. -/
theorem IsConicOn.contDiffOn {s : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsConicOn s f) : ContDiffOn ℝ ⊤ f s := by
  rcases hf.exists_ratio with ⟨A, b, c, a, hs, hEq⟩
  exact ((ConicModel.contDiffOn_ratio A b c a).mono hs).congr (fun _ hx ↦ hEq hx)

/-- Being conic on `s` is equivalent to agreeing there with a quadratic polynomial divided
by the square of an affine map that is nonzero throughout `s`. -/
theorem isConicOn_iff (s : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsConicOn s f ↔
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (a : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ),
        s ⊆ ConicModel.domain a ∧ Set.EqOn f (ConicModel.ratio A b c a) s :=
  Iff.rfl
