/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Simplicial.MorphismDiagram
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Comparison

/-!
# Module pullback comparisons for simplicial ringed sites
-/

-- Private comparison constructions supply the explicit public isomorphisms.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape
open RingedSite
open Sheaf.InternalModule (underlyingApp)

noncomputable section

universe u v w uA vA

namespace RingedSite.Simplicial

end RingedSite.Simplicial

namespace CategoryTheory.SimplicialSites

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Continuous pushforward has the identity cartesian product comparison. -/
private theorem continuousPushforward_mu
    {D E : Type u} [Category.{v} D] [Category.{v} E]
    (F : D ⥤ E) (JD : GrothendieckTopology D) (JE : GrothendieckTopology E)
    [F.IsContinuous JD JE]
    [(F.sheafPushforwardContinuous (Type w) JD JE).Monoidal]
    [PreservesFiniteProducts (F.sheafPushforwardContinuous (Type w) JD JE)]
    (P Q : Sheaf JE (Type w)) :
    Functor.LaxMonoidal.μ (F.sheafPushforwardContinuous (Type w) JD JE) P Q = 𝟙 _ := by
  have h : CartesianMonoidalCategory.prodComparisonIso
      (F.sheafPushforwardContinuous (Type w) JD JE) P Q = Iso.refl _ := by
    ext <;> rfl
  exact (Functor.Monoidal.μ_of_cartesianMonoidalCategory
    (F.sheafPushforwardContinuous (Type w) JD JE) P Q).trans (congrArg Iso.inv h)

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [instWeakSheafify : ∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [instLeftKan : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instMorphismDiagram : IsMorphismDiagram C J]
include instMorphismDiagram instWeakSheafify instLeftKan

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]

variable [UnivLE.{max u v, w}]

/-- The functor `(C.map (𝟙 n)).toFunctor` is the identity on the stage category. -/
private def map_id_toFunctor (n : SimplexCategory) :
    (C.map (𝟙 n)).toFunctor ≅ 𝟭 (C.obj n) :=
  Cat.Hom.toNatIso (eqToIso (C.map_id n))

end CategoryTheory.SimplicialSites
