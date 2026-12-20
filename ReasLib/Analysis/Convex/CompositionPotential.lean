/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Prod.Basic
public import ReasLib.Analysis.Calculus.Gradient.ProdL2
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import ReasLib.Analysis.Calculus.DiagonalFDeriv
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import ReasLib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivatives of a potential composed in one coordinate

The potential `compositionPotential Φ ξ` sends `(x, z)` to `Φ (ξ x, z)`.
Its first directional derivative pairs the two slice gradients of `Φ` with the
transformed first direction and the original second direction, respectively.

With `z` fixed, the second directional derivative adds the Hessian quadratic form
in the lifted direction to a pairing with the second derivative of `ξ`. The
third directional derivative adds a mixed Hessian term and a pairing with the
third derivative of `ξ` to the cubic derivative of `Φ`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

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

noncomputable section

/-- The Hessian quadratic term of a fixed-coordinate composition, evaluated at `(ξ x, z)`
in the lifted direction `(Dξ(x)[d], 0)` in the coordinatewise `L²` product. -/
abbrev compositionPotentialSigmaOne
    (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃) (d : E₁) : ℝ :=
  let l : E₂ × E₃ := (fderiv ℝ ξ x d, 0)
  @inner ℝ (E₂ × E₃) (L2Prod.innerProductSpaceToProd E₂ E₃).toInner l
    (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z) l)

/-- The first summand unfolds to the ambient Hessian quadratic form of `Φ` at `(ξ x, z)`
on the lifted direction `(Dξ(x)[d], 0)`. -/
theorem compositionPotentialSigmaOne_def
    (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃) (d : E₁) :
    compositionPotentialSigmaOne Φ ξ x z d =
      @inner ℝ (E₂ × E₃) (L2Prod.innerProductSpaceToProd E₂ E₃).toInner
        (fderiv ℝ ξ x d, (0 : E₃))
        (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
          (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)
          Φ (ξ x, z) (fderiv ℝ ξ x d, (0 : E₃))) :=
  rfl

/-- The mixed term of a fixed-coordinate composition pairs the gradient of the slice of `Φ`
with the repeated second Fréchet derivative `D²ξ(x)[d, d]`. -/
abbrev compositionPotentialSigmaTwo
    (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃) (d : E₁) : ℝ :=
  inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (ReasLib.secondDirectionalFDeriv ξ x d)

omit [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃] in
/-- The second summand unfolds to the pairing of the first-coordinate slice gradient of `Φ`
with the second directional derivative of `ξ`. -/
theorem compositionPotentialSigmaTwo_def
    (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃) (d : E₁) :
    compositionPotentialSigmaTwo Φ ξ x z d =
      inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (ReasLib.secondDirectionalFDeriv ξ x d) :=
  rfl

omit [CompleteSpace E₂] [CompleteSpace E₃] in
/-- The second derivative of a fixed-coordinate slice along `u` equals the second derivative
along the ambient product line with direction `(u, 0)`. -/
private theorem leftSliceSecondDirectionalDerivative_eq_ambient
    {Φ : E₂ × E₃ → ℝ} {y u : E₂} {z : E₃} :
    secondDirectionalDerivative (fun y' : E₂ ↦ Φ (y', z)) y u =
      @secondDirectionalDerivative (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.normedSpaceToProd E₂ E₃ ℝ) Φ (y, z) (u, (0 : E₃)) := by
  unfold secondDirectionalDerivative
  congr 1
  funext t
  simp only [directionalSlice_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

omit [CompleteSpace E₂] [CompleteSpace E₃] in
/-- Pointwise `C²` regularity on the `L²` product passes to a slice with the second coordinate fixed. -/
private theorem fixedZSliceContDiffAtTwo
    {Φ : E₂ × E₃ → ℝ} {y : E₂} {z : E₃}
    (hΦ : ContDiffAt ℝ 2 (Φ ∘ WithLp.ofLp) (WithLp.toLp 2 (y, z))) :
    ContDiffAt ℝ 2 (fun y' : E₂ ↦ Φ (y', z)) y := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).symm
  have hembed : ContDiffAt ℝ 2 (fun y' : E₂ ↦ e (y', z)) y :=
    e.contDiff.contDiffAt.comp y (contDiff_prodMk_left z).contDiffAt
  have h := ContDiffAt.comp y (g := Φ ∘ WithLp.ofLp) hΦ hembed
  exact h

/-- If `ξ` is `C²` at `x` and `Φ` is `C²` at `(ξ x, z)` in the coordinatewise `L²`
geometry, the second directional derivative of `x' ↦ Φ (ξ x', z)` along `d` is the sum
of the ambient Hessian form on `(Dξ(x)[d], 0)` and the first-coordinate slice gradient
paired with `D²ξ(x)[d, d]`. -/
theorem compositionPotential_secondDirectionalDerivative_eq_sigmaSum
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x d : E₁} {z : E₃}
    (hξ : ContDiffAt ℝ 2 ξ x)
    (hΦ : ContDiffAt ℝ 2 (Φ ∘ WithLp.ofLp) (WithLp.toLp 2 (ξ x, z))) :
    secondDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d =
      compositionPotentialSigmaOne Φ ξ x z d + compositionPotentialSigmaTwo Φ ξ x z d := by
  let g : E₂ → ℝ := fun y ↦ Φ (y, z)
  let line : ℝ → E₁ := fun s ↦ x + s • d
  let slice : ℝ → E₂ := fun s ↦ ξ (line s)
  have hg : ContDiffAt ℝ 2 g (ξ x) := fixedZSliceContDiffAtTwo hΦ
  have hline : ContDiffAt ℝ 2 line 0 := by
    fun_prop
  have hs0 : slice 0 = ξ x := by
    simp only [slice, line, zero_smul, add_zero]
  have hslice : ContDiffAt ℝ 2 slice 0 := by
    have hξ_line : ContDiffAt ℝ 2 ξ (line 0) := by
      simpa only [line, zero_smul, add_zero] using hξ
    exact hξ_line.comp 0 hline
  have hξdiff : DifferentiableAt ℝ ξ x := hξ.differentiableAt (by norm_num)
  have hfirst : deriv slice 0 = fderiv ℝ ξ x d := by
    have h : DifferentiableAt ℝ ξ (x + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hξdiff
    simpa only [zero_smul, add_zero] using ReasLib.deriv_comp_add_smul_of_differentiableAt h
  have hsecond : iteratedDeriv 2 slice 0 = ReasLib.secondDirectionalFDeriv ξ x d := by
    have h : ContDiffAt ℝ (2 : ℕ) ξ (x + (0 : ℝ) • d) := by
      simpa only [Nat.cast_ofNat, zero_smul, add_zero] using hξ
    simpa only [zero_smul, add_zero, ReasLib.secondDirectionalFDeriv] using
      ReasLib.iteratedDeriv_comp_add_smul (n := 2) (t := 0) h
  have hessianTerm :
      iteratedFDeriv ℝ 2 g (ξ x) (fun _ ↦ fderiv ℝ ξ x d) =
        compositionPotentialSigmaOne Φ ξ x z d := by
    let u := fderiv ℝ ξ x d
    have hu : (fun _ : Fin 2 ↦ u) = ![u, u] := by
      ext i
      fin_cases i <;> rfl
    change iteratedFDeriv ℝ 2 g (ξ x) (fun _ ↦ u) = _
    rw [hu, ← secondDirectionalDerivative_eq_iteratedFDeriv hg]
    rw [leftSliceSecondDirectionalDerivative_eq_ambient (Φ := Φ) (z := z)]
    have hΦraw :
        @ContDiffAt ℝ _ (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
          (L2Prod.normedSpaceToProd E₂ E₃ ℝ) ℝ _ _ 2 Φ (ξ x, z) :=
      (@ContinuousLinearEquiv.contDiffAt_comp_iff ℝ (E₂ × E₃) ℝ (WithLp 2 (E₂ × E₃))
        _ (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.normedSpaceToProd E₂ E₃ ℝ)
        _ _ _ _ Φ (ξ x, z) 2
        (@LinearIsometryEquiv.toContinuousLinearEquiv ℝ ℝ (WithLp 2 (E₂ × E₃)) (E₂ × E₃)
          _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
          _ (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule
          (@LinearIsometryEquiv.symm ℝ ℝ (E₂ × E₃) (WithLp 2 (E₂ × E₃))
            _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
            (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule _
            (L2Prod.toLpLinearIsometryEquiv E₂ E₃)))).mp hΦ
    exact @secondDirectionalDerivative_eq_hessian_quadratic_form (E₂ × E₃)
      (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.innerProductSpaceToProd E₂ E₃)
      (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z) (u, 0) hΦraw
  have hg_slice : ContDiffAt ℝ 2 g (slice 0) := hs0.symm ▸ hg
  change iteratedDeriv 2 (g ∘ slice) 0 = _
  rw [iteratedDeriv_vcomp_two hg_slice hslice, hs0, hfirst, hsecond, hessianTerm]
  exact congrArg (compositionPotentialSigmaOne Φ ξ x z d + ·) inner_gradient_left.symm

open scoped ContDiff in
/-- If `ξ` is `C³` at `x` and `Φ` is `C³` at `(ξ x, z)` in the coordinatewise `L²`
geometry, the third directional derivative of `x' ↦ Φ (ξ x', z)` along `d` is the sum of the
ambient cubic derivative along `l = (Dξ(x)[d], 0)`, three times the Hessian pairing of `l`
with `(D²ξ(x)[d, d], 0)`, and the first-coordinate slice gradient paired with `D³ξ(x)[d, d, d]`. -/
theorem compositionPotential_thirdDirectionalDerivative_eq
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x d : E₁} {z : E₃}
    (hξ : ContDiffAt ℝ 3 ξ x)
    (hΦ : @ContDiffAt ℝ _ (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.normedSpaceToProd E₂ E₃ ℝ) ℝ _ _ 3 Φ (ξ x, z)) :
    let l : E₂ × E₃ := (fderiv ℝ ξ x d, 0)
    thirdDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d =
      @thirdDirectionalDerivative (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.normedSpaceToProd E₂ E₃ ℝ) Φ (ξ x, z) l +
        (3 : ℝ) * @inner ℝ (E₂ × E₃) (L2Prod.innerProductSpaceToProd E₂ E₃).toInner
          (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
            (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)
            Φ (ξ x, z) l) (ReasLib.secondDirectionalFDeriv ξ x d, 0) +
        inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (ReasLib.thirdDirectionalFDeriv ξ x d) := by
  let l : E₂ × E₃ := (fderiv ℝ ξ x d, 0)
  let l₂ : E₂ × E₃ := (ReasLib.secondDirectionalFDeriv ξ x d, 0)
  let l₃ : E₂ × E₃ := (ReasLib.thirdDirectionalFDeriv ξ x d, 0)
  let line : ℝ → E₁ := fun s ↦ x + s • d
  let slice : ℝ → E₂ := fun s ↦ ξ (x + s • d)
  let pair : ℝ → E₂ × E₃ := fun s ↦ (slice s, z)
  let rawGroup := L2Prod.normedAddCommGroupToProd E₂ E₃
  let rawSpace := L2Prod.normedSpaceToProd E₂ E₃ ℝ
  -- Transport the ordinary coordinate pair through the L² model to the raw product.
  let fromLp :=
    @LinearIsometryEquiv.toContinuousLinearEquiv ℝ ℝ (WithLp 2 (E₂ × E₃)) (E₂ × E₃)
      _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      _ (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule
      (@LinearIsometryEquiv.symm ℝ ℝ (E₂ × E₃) (WithLp 2 (E₂ × E₃))
        _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
        (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule _
        (L2Prod.toLpLinearIsometryEquiv E₂ E₃))
  let toRaw := (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).symm.trans fromLp
  let lift : ℝ → E₂ × E₃ := toRaw.toContinuousLinearMap ∘ pair
  have htoRaw (p : E₂ × E₃) : toRaw p = p := rfl
  have hlift (s : ℝ) : lift s = pair s := htoRaw (pair s)
  have hzero : lift 0 = (ξ x, z) := by
    simp only [hlift, pair, slice, zero_smul, add_zero]
  have hline : ContDiffAt ℝ 3 line 0 := by fun_prop
  have hξ₀ : ContDiffAt ℝ 3 ξ (line 0) := by
    simpa only [line, zero_smul, add_zero] using hξ
  have hslice : ContDiffAt ℝ 3 slice 0 := hξ₀.comp 0 hline
  have hconst : ContDiffAt ℝ 3 (fun _ : ℝ ↦ z) 0 := contDiffAt_const
  have hpair : @ContDiffAt ℝ _ ℝ _ _ (E₂ × E₃) Prod.normedAddCommGroup
      Prod.normedSpace 3 pair 0 := hslice.prodMk hconst
  have hlift₃ : @ContDiffAt ℝ _ ℝ _ _ (E₂ × E₃) rawGroup rawSpace 3 lift 0 := by
    have htransport := @ContinuousLinearEquiv.contDiff ℝ (E₂ × E₃) (E₂ × E₃) _
      Prod.normedAddCommGroup Prod.normedSpace rawGroup rawSpace 3 toRaw
    exact @ContDiffAt.comp ℝ ℝ (E₂ × E₃) (E₂ × E₃) _ _ _
      Prod.normedAddCommGroup Prod.normedSpace rawGroup rawSpace
      pair toRaw 3 0
      (@ContDiff.contDiffAt ℝ _ (E₂ × E₃) Prod.normedAddCommGroup Prod.normedSpace
        (E₂ × E₃) rawGroup rawSpace
        toRaw (pair 0) 3 htransport) hpair
  have hfirst : deriv slice 0 = fderiv ℝ ξ x d := by
    simpa only [slice, line, zero_smul, add_zero] using
      (ReasLib.deriv_comp_add_smul_of_differentiableAt (h := d) (t := 0)
        (hξ₀.differentiableAt (by norm_num)))
  have hderiv : deriv lift 0 = l := by
    have hp := (hslice.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) z)
    change deriv lift 0 = (fderiv ℝ ξ x d, 0)
    rw [← hfirst]
    exact (toRaw.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp).deriv
  -- The constant second coordinate contributes zero at every positive order.
  have hjets (n : ℕ) (hn : n ≠ 0) (hle : (n : ℕ∞ω) ≤ 3) :
      @iteratedDeriv ℝ _ (E₂ × E₃) rawGroup rawSpace n lift 0 = (iteratedDeriv n slice 0, 0) := by
    change (@iteratedFDeriv ℝ _ ℝ _ _ (E₂ × E₃) rawGroup rawSpace n
      (toRaw.toContinuousLinearMap ∘ pair) 0) (fun _ ↦ 1) = _
    rw [@ContinuousLinearMap.iteratedFDeriv_comp_left ℝ ℝ (E₂ × E₃) (E₂ × E₃) _ _ _
      Prod.normedAddCommGroup Prod.normedSpace
      rawGroup rawSpace 0 3 pair toRaw.toContinuousLinearMap hpair n hle]
    change toRaw ((@iteratedFDeriv ℝ _ ℝ _ _ (E₂ × E₃) Prod.normedAddCommGroup
      Prod.normedSpace n pair 0) (fun _ ↦ 1)) = _
    rw [htoRaw, show pair = (fun s ↦ (slice s, z)) from rfl,
      iteratedFDeriv_prodMk hslice hconst hle, iteratedFDeriv_const_of_ne hn]
    rfl
  have hsecond : @iteratedDeriv ℝ _ (E₂ × E₃) rawGroup rawSpace 2 lift 0 = l₂ := by
    have hξ₂ : ContDiffAt ℝ (2 : ℕ) ξ (line 0) := hξ₀.of_le (by norm_num)
    rw [hjets 2 (by decide) (by norm_num)]
    simpa only [l₂, slice, line, zero_smul, add_zero,
      ReasLib.secondDirectionalFDeriv] using
      congrArg (fun v : E₂ ↦ (v, (0 : E₃)))
        (ReasLib.iteratedDeriv_comp_add_smul (n := 2) (t := 0) hξ₂)
  have hthird : @iteratedDeriv ℝ _ (E₂ × E₃) rawGroup rawSpace 3 lift 0 = l₃ := by
    have hξ₃ : ContDiffAt ℝ (3 : ℕ) ξ (line 0) := by simpa only [Nat.cast_ofNat] using hξ₀
    rw [hjets 3 (by decide) (by norm_num)]
    simpa only [l₃, slice, line, zero_smul, add_zero,
      ReasLib.thirdDirectionalFDeriv] using
      congrArg (fun v : E₂ ↦ (v, (0 : E₃)))
        (ReasLib.iteratedDeriv_comp_add_smul (n := 3) (t := 0) hξ₃)
  have hΦlift : @ContDiffAt ℝ _ (E₂ × E₃) rawGroup rawSpace ℝ _ _ 3 Φ (lift 0) :=
    hzero.symm ▸ hΦ
  have hΦ₂ := @ContDiffAt.of_le ℝ _ (E₂ × E₃) rawGroup rawSpace ℝ _ _
    Φ (ξ x, z) 2 3 hΦ (by norm_num)
  have hΦdiff := @ContDiffAt.differentiableAt ℝ _ (E₂ × E₃) rawGroup rawSpace ℝ _ _
    Φ (ξ x, z) 3 hΦ (by norm_num)
  -- The transported product norm induces the ordinary product topology.
  have hpairing : fderiv ℝ Φ (ξ x, z) l₃ =
      inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (ReasLib.thirdDirectionalFDeriv ξ x d) := by
    simpa only [l₃, inner_zero_right, add_zero] using
      (ReasLib.fderiv_prod_eq_sum_inner_sliceGradient (u := ReasLib.thirdDirectionalFDeriv ξ x d)
        (v := (0 : E₃)) hΦdiff)
  have hsymm := @ContDiffAt.isSymmSndFDerivAt ℝ _ (E₂ × E₃) ℝ rawGroup rawSpace
    _ _ Φ (ξ x, z) 2 hΦ₂ (by norm_num)
  have hswap := @IsSymmSndFDerivAt.iteratedFDeriv_cons ℝ _ (E₂ × E₃) ℝ rawGroup rawSpace
    _ _ Φ (ξ x, z) l₂ l hsymm
  have hhessian := @hessian_apply_inner (E₂ × E₃) rawGroup
    (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)
    Φ (ξ x, z) l l₂
  have hcubic := @thirdDirectionalDerivative_eq_iteratedFDeriv (E₂ × E₃) rawGroup rawSpace
    Φ (ξ x, z) l hΦ
  change iteratedDeriv 3 (Φ ∘ lift) 0 = _
  rw [@iteratedDeriv_vcomp_three ℝ (E₂ × E₃) ℝ _ rawGroup rawSpace _ _ Φ lift 0 hΦlift hlift₃,
    hderiv, hsecond, hthird, hzero,
    hswap, ← hhessian, ← hcubic, hpairing]
  simp only [l, l₂]
  ring

end
