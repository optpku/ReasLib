/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Projective
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteVanishing

/-!
# Tor sheaves of the kernel ideal on the polynomial site

The sheaf `Tor_n^O(𝒥, underline{B})` on `C_{B/A}`, obtained objectwise as
left-derived extension of scalars of `Ker(P ⟶ B)` along `P ⟶ B`.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open HomologicalComplex
open scoped TensorProduct

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial.Site

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The objectwise derived scalar extension `Tor_n^P(Ker(P ⟶ B), B)`, in the presence of the
induced `P`-algebra structure on `B`. -/
def kernelTorObjWith (n : ℕ) (X : Algebra.PolynomialOver A B) [Algebra X.obj.left B] :
    ModuleCat.{u} B :=
  ((ModuleCat.extendScalars (algebraMap X.obj.left B)).leftDerived n).obj
    (ModuleCat.of X.obj.left (RingHom.ker (algebraMap X.obj.left B)))

/-- The objectwise derived scalar extension `Tor_n^P(Ker(P ⟶ B), B)`. -/
def kernelTorObj (n : ℕ) (X : Algebra.PolynomialOver A B) : ModuleCat.{u} B :=
  @kernelTorObjWith A B _ _ _ n X (algebraToBase X)

/-- The canonical morphism `Tor_0^P(Ker(P ⟶ B), B) ⟶ J/J² ⊗_P B` obtained from
`leftDerivedZeroIsoSelf` and extension of scalars along `toCotangent`. -/
def kernelTorZeroHomWith (X : Algebra.PolynomialOver A B) [Algebra X.obj.left B] :
    kernelTorObjWith 0 X ⟶ conormalObjWith X :=
  ((ModuleCat.extendScalars (algebraMap X.obj.left B)).leftDerivedZeroIsoSelf).hom.app
      (ModuleCat.of X.obj.left (RingHom.ker (algebraMap X.obj.left B))) ≫
    (ModuleCat.extendScalars (algebraMap X.obj.left B)).map
      (ModuleCat.ofHom (RingHom.ker (algebraMap X.obj.left B)).toCotangent) ≫
    (ModuleCat.ExtendScalars.tensorIso
      (ModuleCat.of X.obj.left (RingHom.ker (algebraMap X.obj.left B)).Cotangent)).hom

end CommAlgCat.Over.Polynomial.Site
