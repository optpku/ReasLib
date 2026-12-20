/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Data.Matrix.Mul
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.DottedArrow
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Map

/-!
# Polynomial maps of affine space and their Jacobians

A family of polynomials determines a morphism `𝔸ⁿ_k ⟶ 𝔸ᵐ_k`. Its Jacobian matrix
evaluated at a closed `k`-point represents the induced map on relative tangent spaces
under their coordinate identifications.
-/

@[expose] public section

open CategoryTheory MvPolynomial
open scoped AlgebraicGeometry DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

open Scheme.Hom

/-- Evaluate a polynomial in `n` variables on the standard coordinates of affine `n`-space
over `k`. -/
def evalOnCoords {k : Type u} [Field k] (n : ℕ) (p : MvPolynomial (Fin n) k) :
    Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤) :=
  eval₂
    (((𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).appTop).hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom)
    (fun i ↦ coord (Spec (.of k)) (ULift.up i)) p

/-- The morphism `𝔸ⁿ_k ⟶ 𝔸ᵐ_k` over `Spec k` determined by a family of `m` polynomials in
`n` variables. -/
def homOfPolynomials {k : Type u} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of k)) :=
  homOfVector (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) fun j ↦
    evalOnCoords n (F j.down)

/-- The Jacobian matrix `A = (∂Fⱼ/∂xᵢ)` of a polynomial family, with rows indexed by output
polynomials and columns indexed by input variables. -/
def jacobianMatrix {k : Type u} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) k) :=
  fun j i ↦ pderiv i (F j)

/-- The `k`-coordinates of a closed point of affine `n`-space over an algebraically closed
field, read off the associated `k`-point. -/
def coordsOfClosedPoint {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x}) : Fin n → k :=
  fun i ↦
    (Scheme.ΓSpecIso (.of k)).hom
      ((pointOfClosedPoint (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).appTop
        (coord (Spec (.of k)) (ULift.up i)))

/-- The value of the polynomial Jacobian matrix at a `k`-tuple. -/
def jacobianMatrixEval {k : Type u} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) :
    Matrix (Fin m) (Fin n) k :=
  fun j i ↦ eval a (jacobianMatrix F j i)

/-- Read the coordinate vector of a relative tangent vector of affine `n`-space at a closed
point, by evaluating the derivation on germs of the standard coordinates and transporting
along `residueFieldIsoBase`. -/
def coordsOfTangent {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x})
    (D : tangentSpaceAt (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x) :
    Fin n → k :=
  fun i ↦
    (residueFieldIsoBase (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).hom
      (D ((𝔸(ULift.{u} (Fin n); Spec (.of k))).presheaf.Γgerm x
        (coord (Spec (.of k)) (ULift.up i))))

/-- The morphism `Spec k[ε] ⟶ 𝔸ⁿ_k` with coordinates `aᵢ + vᵢ ε`. -/
def homOfDualNumberCoords {k : Type u} [Field k] (n : ℕ) (a v : Fin n → k) :
    Spec (CommRingCat.of (k[ε])) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k (k[ε])))) fun j ↦
    (Scheme.ΓSpecIso (.of (k[ε]))).inv (a j.down, v j.down)

/-- The ring equivalence `k[ε] ≃+* κ(x)[ε]` induced by `residueFieldIsoBase` at a closed
point of affine space. -/
def dualNumberResidueFieldIso {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x}) :
    k[ε] ≃+* ((𝔸(ULift.{u} (Fin n); Spec (.of k))).residueField x)[ε] :=
  let φ := residueFieldIsoBase (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx
  { toFun := fun z ↦ (φ.inv.hom z.1, φ.inv.hom z.2)
    invFun := fun z ↦ (φ.hom.hom z.1, φ.hom.hom z.2)
    left_inv := fun z ↦
      Prod.ext (CommRingCat.hom_inv_apply φ z.1) (CommRingCat.hom_inv_apply φ z.2)
    right_inv := fun z ↦
      Prod.ext (CommRingCat.inv_hom_apply φ z.1) (CommRingCat.inv_hom_apply φ z.2)
    map_mul' := fun z w ↦ by
      apply Prod.ext
      · exact map_mul φ.inv.hom z.1 w.1
      · change φ.inv.hom (z.1 * w.2 + z.2 * w.1) =
          φ.inv.hom z.1 * φ.inv.hom w.2 + φ.inv.hom z.2 * φ.inv.hom w.1
        simp only [map_add, map_mul]
    map_add' := fun z w ↦
      Prod.ext (map_add φ.inv.hom z.1 w.1) (map_add φ.inv.hom z.2 w.2) }

/-- Applying `dualNumberResidueFieldIso` acts coefficientwise by `residueFieldIsoBase.inv`. -/
theorem dualNumberResidueFieldIso_apply {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x}) (z : k[ε]) :
    dualNumberResidueFieldIso hx z =
      ((residueFieldIsoBase
          (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).inv.hom z.1,
        (residueFieldIsoBase
          (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).inv.hom z.2) := rfl

/-- The inverse of `dualNumberResidueFieldIso` acts coefficientwise by
`residueFieldIsoBase.hom`. -/
theorem dualNumberResidueFieldIso_symm_apply {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x})
    (z : ((𝔸(ULift.{u} (Fin n); Spec (.of k))).residueField x)[ε]) :
    (dualNumberResidueFieldIso hx).symm z =
      ((residueFieldIsoBase
          (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).hom.hom z.1,
        (residueFieldIsoBase
          (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) x hx).hom.hom z.2) := rfl

/-- The dual-number lift of a closed point of affine space in the direction of a coordinate
tangent vector. -/
def tangentDualNumberHom {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))} (hx : IsClosed {x}) (v : Fin n → k) :
    Spec (CommRingCat.of (((𝔸(ULift.{u} (Fin n); Spec (.of k))).residueField x)[ε])) ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  Spec.map (CommRingCat.ofHom (dualNumberResidueFieldIso hx).toRingHom) ≫
    homOfDualNumberCoords n (coordsOfClosedPoint hx) v

end AlgebraicGeometry.AffineSpace
