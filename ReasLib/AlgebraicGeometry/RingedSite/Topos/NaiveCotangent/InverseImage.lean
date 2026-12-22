/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.RingTheory.Nilpotent.Defs
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.ExistenceObstruction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Functoriality
public import Mathlib.Algebra.Category.Ring.Colimits

/-!
# Auxiliary constructions for inverse image of the naive cotangent complex

For a sheaf of commutative rings, the free algebra construction is left adjoint
to the functor taking an algebra to its underlying sheaf of sets. The file also
constructs the factorization of a linear map out of an ideal `I` through its
cotangent module `I/I²` when the map kills products of elements of `I`.
These are auxiliary constructions for the inverse-image comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite
noncomputable section
set_option backward.privateInPublic true
universe w
namespace RingedSite.ToposHom.NaiveCotangent

section InverseImage

namespace InverseImage

open CategoryTheory.Sheaf CategoryTheory.Sheaf.InternalRing CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.MorphismOfTopoiIn

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (forget RingCat.{w})]
variable [JD.HasSheafCompose (forget RingCat.{w})]
variable [JC.HasSheafCompose (forget CommRingCat.{w})]
variable [JD.HasSheafCompose (forget CommRingCat.{w})]
variable [HasWeakSheafify JC CommRingCat.{w}]
variable [HasWeakSheafify JD CommRingCat.{w}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{w}]
variable (f : MorphismOfTopoiIn.{uC, uD, vC, vD, w} JC JD)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The free algebra functor is left adjoint to its underlying sheaf functor. -/
private def freeForgetAdjunction {E : Type*} [Category* E]
    {K : GrothendieckTopology E} [HasWeakSheafify K CommRingCat.{w}]
    [K.HasSheafCompose (forget CommRingCat.{w})]
    [HasColimitsOfShape (Discrete WalkingPair) (Sheaf K CommRingCat.{w})]
    (A : Sheaf K CommRingCat.{w}) :
    Sheaf.composeAndSheafify K CommRingCat.free ⋙ Under.costar A ⊣
      Under.forget A ⋙ sheafCompose K (forget CommRingCat.{w}) :=
  (Sheaf.adjunction K CommRingCat.adj).comp (Under.costarAdjForget A)

variable [hcolC : HasColimitsOfShape (Discrete WalkingPair) (Sheaf JC CommRingCat.{w})]
variable [hcolD : HasColimitsOfShape (Discrete WalkingPair) (Sheaf JD CommRingCat.{w})]

variable [JC.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [JD.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasSheafify JC AddCommGrpCat.{w}] [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify JD AddCommGrpCat.{w}] [JD.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {P B : Sheaf JC CommRingCat.{w}}

open CategoryTheory.Sheaf.InternalModule

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A linear map annihilating the square ideal descends to the cotangent quotient. -/
private def cotangentLiftMap (R : CommRingCat.{w}) (I : Ideal R) (M : _root_.ModuleCat R)
    (g : I → M) (ha : ∀ x y, g (x + y) = g x + g y)
    (hs : ∀ (r : R) x, g (r • x) = r • g x)
    (hp : ∀ x y, g (x * y) = 0) : _root_.ModuleCat.of R I.Cotangent ⟶ M :=
  _root_.ModuleCat.ofHom (Ideal.Cotangent.lift
    { toFun := g, map_add' := ha, map_smul' := hs } hp)

variable {A : Sheaf JC CommRingCat.{w}}

variable {O : Sheaf JD CommRingCat.{w}}

end InverseImage
end InverseImage

end RingedSite.ToposHom.NaiveCotangent
