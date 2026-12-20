/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Geometric fibers and strict henselization

For a morphism `X ⟶ S` and a geometric point of `S`, a map over `S` from the spectrum
of the geometric point's field to a chosen strict henselization induces a map from the
geometric fiber of `X` to the base change of `X` to that strict henselization.
The construction uses the identity on `X` in the map of pullbacks.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (sbar : GeometricPoint S)
variable (RshS : Type u) [CommRing RshS]
variable [Algebra (S.presheaf.stalk sbar.image) RshS]
variable [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) RshS]

/-- The comparison `Spec(κ(s̄)) ⟶ Spec(O^{sh}_{S,s̄})` over `S` induces
`X ×_S Spec(κ(s̄)) ⟶ X ×_S Spec(O^{sh}_{S,s̄})`. -/
def geometricFiberToHenselized
    (iS : Spec (.of sbar.K) ⟶ strictHenselizationScheme S sbar RshS)
    (hiS : iS ≫ strictHenselizationMap S sbar RshS = sbar.hom) :
    pullback f sbar.hom ⟶ pullback f (strictHenselizationMap S sbar RshS) :=
  pullback.map f sbar.hom f (strictHenselizationMap S sbar RshS) (𝟙 X) iS (𝟙 S)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id sbar.hom).trans hiS.symm)

end AlgebraicGeometry.Scheme.Etale

end
