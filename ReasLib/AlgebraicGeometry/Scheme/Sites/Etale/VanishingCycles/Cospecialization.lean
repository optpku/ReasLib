/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Geometric fibre projections for étale cospecialization

Let `f : X ⟶ S` be a scheme morphism and choose a strict henselization of
`S` at a geometric point. Base change of `X` to the strict henselization
gives the henselized fibre. For a geometric point of the strict henselization,
`cospecializationH` is the projection from the corresponding geometric
fibre to the henselized fibre, given by the first projection of the pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open DerivedCategory.TStructure

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.EtaleVanishingCycles

variable {X S : Scheme.{u}} (f : X ⟶ S) (sbar : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk sbar.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) Rsh]
variable (tbar : GeometricPoint (strictHenselizationScheme S sbar Rsh))

/-- The projection from the geometric fibre over `tbar` to the henselized fibre. -/
def cospecializationH :
    pullback (pullback.snd f (strictHenselizationMap S sbar Rsh)) tbar.hom ⟶
      henselizedFiber f sbar Rsh :=
  pullback.fst (pullback.snd f (strictHenselizationMap S sbar Rsh)) tbar.hom

/-- The geometric-fibre projection is the first projection of the chosen pullback. -/
theorem cospecializationH_def :
    cospecializationH f sbar Rsh tbar =
      pullback.fst (pullback.snd f (strictHenselizationMap S sbar Rsh)) tbar.hom :=
  rfl

-- Local declaration justification (metaprogramming implementation): The private specialization fixes the Grothendieck universe for exposed cochain-derived constructions.

-- Local declaration justification (metaprogramming implementation): The exposed functor uses the private universe-fixed derivability proof, without exposing an extra assumption.

-- Local declaration justification (metaprogramming implementation): The computation statement uses the same private universe-fixed derivability proof as the exposed functor.

-- Local declaration justification (metaprogramming implementation): The private identity-derived witness must be available to the exposed derived-unit construction.
set_option backward.privateInPublic true in
/-- The identity of the derived category is the right derived functor of `Q`. -/
private instance isRightDerived_id_Q (Y : Scheme.{u}) :
    (𝟭 (Complexes Y)).IsRightDerivedFunctor
      (Functor.rightUnitor
        (DerivedCategory.Q : CochainComplex (Coefficients Y) ℤ ⥤ Complexes Y)).inv
      (HomologicalComplex.quasiIso (Coefficients Y) (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (Coefficients Y) (ComplexShape.up ℤ))
    (𝟭 (Complexes Y)) (Functor.rightUnitor DerivedCategory.Q)

-- Local declaration justification (metaprogramming implementation): The exposed cochain comparison uses the private universe-fixed derivability proof.

-- Local declaration justification (metaprogramming implementation): The exposed descent uses the private proved identity-derived witness.

end AlgebraicGeometry.Scheme.EtaleVanishingCycles

namespace AlgebraicGeometry.Scheme

open EtaleVanishingCycles

variable {X S : Scheme.{u}} (f : X ⟶ S) (sbar : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk sbar.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) Rsh]
variable (tbar : GeometricPoint (strictHenselizationScheme S sbar Rsh))
variable (iS : Spec (.of sbar.K) ⟶ strictHenselizationScheme S sbar Rsh)
variable (hiS : iS ≫ strictHenselizationMap S sbar Rsh = sbar.hom)

end AlgebraicGeometry.Scheme
