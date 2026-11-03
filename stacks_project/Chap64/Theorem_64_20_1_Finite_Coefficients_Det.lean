/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import stacks_project.Chap64.Proposition_64_10_2_Trace

/-!
# Determinants `det(1 - T f)` of finite-projective modules and perfect complexes

This leaf owns the reverse characteristic series `det(1 - T f)` on finite
projective modules, bounded finite-projective cochain complexes, and perfect
objects of `D(R)`, valued in `R⟦X⟧`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory HomologicalComplex Matrix
open scoped Polynomial

namespace PowerSeries

variable {R : Type u} [CommRing R]

/-- Substitute `X ↦ X ^ d` in a formal power series. When `d = 0` this is the
constant series on the constant coefficient, matching evaluation at `X ^ 0 = 1`. -/
def substXPow (d : ℕ) (φ : PowerSeries R) : PowerSeries R :=
  if h : d = 0 then C (constantCoeff φ) else expand d h φ

end PowerSeries

namespace LinearMap.FiniteProjective

variable {R : Type u} [CommRing R]

/-- The reverse characteristic series `det(1 - T f)` of an endomorphism of a
finite projective module, as a formal power series. -/
def detOneSubT {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (f : Module.End R M) :
    PowerSeries R :=
  let h := Module.Finite.exists_comp_eq_id_of_projective R M
  (charpolyRev (LinearMap.toMatrix'
      (h.choose_spec.choose_spec.choose ∘ₗ f ∘ₗ h.choose_spec.choose)) : PowerSeries R)

end LinearMap.FiniteProjective

namespace CochainComplex.IsBoundedFiniteProjective

variable {R : Type u} [CommRing R]
variable {P : CochainComplex (ModuleCat R) ℤ} [hP : P.IsBoundedFiniteProjective]

/-- The alternating reverse characteristic series of an endomorphism of a bounded
finite-projective cochain complex, as a formal power series. Even degrees
contribute `det(1 - T fᵢ)` and odd degrees contribute its inverse. -/
def detOneSubT (f : P ⟶ P) : PowerSeries R :=
  let h := hP.bounded
  let a := h.choose
  let b := h.choose_spec.choose
  ∏ i ∈ Finset.Icc a b,
    if Even i then
      LinearMap.FiniteProjective.detOneSubT (ModuleCat.Hom.hom (f.f i))
    else
      PowerSeries.invOfUnit
        (LinearMap.FiniteProjective.detOneSubT (ModuleCat.Hom.hom (f.f i))) 1

end CochainComplex.IsBoundedFiniteProjective

namespace DerivedCategory.IsPerfect

variable {R : Type u} [CommRing R]

/-- The reverse characteristic series of an endomorphism of a perfect object of
`D(R)`, as a formal power series. -/
def detOneSubT {K : DerivedCategory (ModuleCat R)}
    (hK : DerivedCategory.IsPerfect K) (f : End K) : PowerSeries R :=
  let P := hK.choose
  let e := hK.choose_spec.choose.symm
  let instFP := hK.choose_spec.choose_spec
  let hb := instFP.bounded
  let b := hb.choose_spec.choose
  let instLE := hb.choose_spec.choose_spec.2
  -- Local instance justification (noncanonical choice): `isKProjective_of_projective` needs a chosen `IsStrictlyLE` bound, which is not unique, so it cannot be a global instance from `IsBoundedFiniteProjective`.
  haveI : P.IsStrictlyLE b := instLE
  -- Local instance justification (noncanonical choice): K-projectivity of a bounded finite-projective complex depends on that chosen `IsStrictlyLE` bound, so it is not a global instance from `IsBoundedFiniteProjective`.
  haveI : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  let g := e.hom ≫ f ≫ e.inv
  let iso := DerivedCategory.quotientCompQhIso (ModuleCat R)
  let g' := iso.hom.app P ≫ g ≫ iso.inv.app P
  let hmap := Function.surjInv
    (CochainComplex.IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient _ _).obj P)).surjective g'
  let fP := (HomotopyCategory.quotient _ _).preimage hmap
  @CochainComplex.IsBoundedFiniteProjective.detOneSubT _ _ P instFP fP

end DerivedCategory.IsPerfect
