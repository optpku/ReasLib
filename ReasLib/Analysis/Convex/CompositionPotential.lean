module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Prod.Basic
public import ReasLib.Analysis.Calculus.Gradient.ProdL2
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

universe u v w

section

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
variable (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃)

/-- The real-valued potential obtained by precomposing `Φ` with `ξ` on the first coordinate
and leaving the second coordinate unchanged. -/
abbrev compositionPotential : E₁ × E₃ → ℝ :=
  Φ ∘ Prod.map ξ id

/-- Evaluating `compositionPotential Φ ξ` at `(x, z)` gives `Φ (ξ x, z)`. -/
@[simp] theorem compositionPotential_apply :
    compositionPotential Φ ξ (x, z) = Φ (ξ x, z) :=
  rfl

end

open scoped Gradient

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

namespace ReasLib

omit [CompleteSpace E₂] [CompleteSpace E₃] in
/-- If `ξ` is differentiable at `x` and `Φ` at `(ξ x, z)`, the Fréchet derivative of
`(x, z) ↦ Φ (ξ x, z)` is the derivative of `Φ` composed with the product of the
derivative of `ξ` and the identity on the second coordinate. -/
theorem hasFDerivAt_compositionPotential
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x : E₁} {z : E₃}
    (hξ : DifferentiableAt ℝ ξ x) (hΦ : DifferentiableAt ℝ Φ (ξ x, z)) :
    HasFDerivAt (compositionPotential Φ ξ)
      ((fderiv ℝ Φ (ξ x, z)).comp
        ((fderiv ℝ ξ x).prodMap (ContinuousLinearMap.id ℝ E₃))) (x, z) := by
  have hmap_has :
      HasFDerivAt (Prod.map ξ (id : E₃ → E₃))
        ((fderiv ℝ ξ x).prodMap (ContinuousLinearMap.id ℝ E₃)) (x, z) := by
    simpa using HasFDerivAt.prodMap (x, z) hξ.hasFDerivAt (hasFDerivAt_id z)
  exact hΦ.hasFDerivAt.comp (x, z) hmap_has

private theorem fderiv_compositionPotential_eq_sum_inner_sliceGradient
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x h : E₁} {z v : E₃}
    (hξ : DifferentiableAt ℝ ξ x) (hΦ : DifferentiableAt ℝ Φ (ξ x, z)) :
    fderiv ℝ (compositionPotential Φ ξ) (x, z) (h, v) =
      inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (fderiv ℝ ξ x h) +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (ξ x, z')) z) v := by
  have hcomp :
      fderiv ℝ (compositionPotential Φ ξ) (x, z) (h, v) =
        fderiv ℝ Φ (ξ x, z) (fderiv ℝ ξ x h, v) := by
    rw [(hasFDerivAt_compositionPotential hξ hΦ).fderiv]
    simp
  calc
    fderiv ℝ (compositionPotential Φ ξ) (x, z) (h, v)
        = fderiv ℝ Φ (ξ x, z) (fderiv ℝ ξ x h, v) := hcomp
    _ = inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (fderiv ℝ ξ x h) +
          inner ℝ (∇ (fun z' : E₃ ↦ Φ (ξ x, z')) z) v :=
      fderiv_prod_eq_sum_inner_sliceGradient hΦ

end ReasLib

/-- If `ξ` is differentiable at `x` and `Φ` at `(ξ x, z)`, the line derivative of
`ψ(x, z) = Φ (ξ x, z)` in direction `(h, v)` is the sum of the first slice gradient
paired with `Dξ(x)[h]` and the second slice gradient paired with `v`. -/
theorem compositionPotential_lineDeriv_eq_sum_partialGradient_pairings
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x h : E₁} {z v : E₃}
    (hξ : DifferentiableAt ℝ ξ x) (hΦ : DifferentiableAt ℝ Φ (ξ x, z)) :
    lineDeriv ℝ (compositionPotential Φ ξ) (x, z) (h, v) =
      inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (fderiv ℝ ξ x h) +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (ξ x, z')) z) v := by
  rw [(ReasLib.hasFDerivAt_compositionPotential hξ hΦ).differentiableAt.lineDeriv_eq_fderiv]
  exact ReasLib.fderiv_compositionPotential_eq_sum_inner_sliceGradient hξ hΦ
