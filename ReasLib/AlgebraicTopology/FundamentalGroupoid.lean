/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.Topology.Category.TopCat.Opens

/-!
# Fundamental groupoids of path-connected spaces

The fundamental groupoid of a path-connected space is a connected category. Choosing
a path from a basepoint to each point gives an equivalence with the one-object
category of the fundamental group at that basepoint. The inverse to the inclusion
transports a path class to a loop class by composing with the chosen paths at its
endpoints.

The module also records that functors out of the fundamental groupoid of an open
subspace send endpoint-fixed homotopic paths to the same morphism.
-/

@[expose] public section

universe u v

open CategoryTheory
open Path.Homotopic.Quotient
open scoped FundamentalGroupoid

namespace FundamentalGroupoid

/-- The fundamental groupoid of a path-connected space is a connected category. -/
instance instIsConnected {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    CategoryTheory.IsConnected (FundamentalGroupoid X) := by
  refine CategoryTheory.IsConnected.of_any_functor_const_on_obj ?_
  intro α F x y
  ext
  exact CategoryTheory.Discrete.eq_of_hom <|
    F.map (show x ⟶ y from fromPath ⟦PathConnectedSpace.somePath x.as y.as⟧)

noncomputable section

/-- A functor out of an open subspace's fundamental groupoid identifies the
morphisms represented by endpoint-fixed homotopic paths. -/
theorem map_eq_of_homotopic_paths
    {X : Type u} [TopologicalSpace X]
    (U : TopologicalSpace.Opens (TopCat.of X))
    {C : Type v} [Category C]
    (F : πₓ (TopCat.of U) ⥤ C)
    {x y : U} {p q : Path x y}
    (h : Path.Homotopic p q) :
    F.map (fromPath ⟦p⟧) = F.map (fromPath ⟦q⟧) := by
  exact congrArg F.map ((fromPath_eq_iff_homotopic p q).2 h)


/-- The canonical one-object inclusion sends its unique object to the basepoint object. -/
theorem fundamentalGroupInclusionObj {X : Type u} [TopologicalSpace X] (x : X) :
    (SingleObj.functor (MonoidHom.id (FundamentalGroup X x))).obj
        (SingleObj.star (FundamentalGroup X x)) =
      FundamentalGroupoid.mk x := rfl

/-- Equality of fundamental-groupoid objects induced by equality of points. -/
lemma fundamentalGroupoidMkEq {X : Type u} {x y : X} (h : x = y) :
    FundamentalGroupoid.mk x = FundamentalGroupoid.mk y := by
  cases h
  rfl

/-- A chosen isomorphism from the basepoint object to any object in a path-connected space. -/
noncomputable def basepointPathIso {X : Type u} [TopologicalSpace X]
    (x y : X) [PathConnectedSpace X] :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  -- Local instance justification (noncanonical choice): the conditional selects a path isomorphism by point equality.
  letI : DecidableEq X := Classical.decEq X
  if h : y = x then
    eqToIso (fundamentalGroupoidMkEq h.symm)
  else
    (Groupoid.isoEquivHom _ _).symm (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath x y⟧)

/-- The chosen basepoint isomorphism at the basepoint is the identity. -/
lemma basepointPathIsoSelf {X : Type u} [TopologicalSpace X]
    (x : X) [PathConnectedSpace X] :
    basepointPathIso x x = Iso.refl (FundamentalGroupoid.mk x) := by
  simp [basepointPathIso]

/-- The functor transporting the fundamental groupoid to the one-object category of a basepoint fundamental group. -/
def fundamentalGroupoidToSingleObj {X : Type u} [TopologicalSpace X]
    (x : X) [PathConnectedSpace X] :
    FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X x) where
  obj _ := SingleObj.star (FundamentalGroup X x)
  map {y z} f :=
    FundamentalGroup.fromArrow ((basepointPathIso x y.as).hom ≫ f ≫ (basepointPathIso x z.as).inv)
  map_id y := by
    change FundamentalGroup.fromArrow ((basepointPathIso x y.as).hom ≫ 𝟙 y ≫
      (basepointPathIso x y.as).inv) = 1
    simp
  map_comp {X} {Y} {Z} f g := by
    change ((basepointPathIso x X.as).hom ≫ (f ≫ g) ≫ (basepointPathIso x Z.as).inv :
        FundamentalGroup _ x) =
      (((basepointPathIso x X.as).hom ≫ f ≫ (basepointPathIso x Y.as).inv : FundamentalGroup _ x) ≫
        ((basepointPathIso x Y.as).hom ≫ g ≫ (basepointPathIso x Z.as).inv : FundamentalGroup _ x))
    calc
      (basepointPathIso x X.as).hom ≫ (f ≫ g) ≫ (basepointPathIso x Z.as).inv
          = (basepointPathIso x X.as).hom ≫ f ≫
              ((basepointPathIso x Y.as).inv ≫ (basepointPathIso x Y.as).hom) ≫ g ≫
                (basepointPathIso x Z.as).inv := by simp [Category.assoc]
      _ = (((basepointPathIso x X.as).hom ≫ f ≫ (basepointPathIso x Y.as).inv : FundamentalGroup _ x) ≫
            ((basepointPathIso x Y.as).hom ≫ g ≫ (basepointPathIso x Z.as).inv : FundamentalGroup _ x)) := by
            simp [Category.assoc]

/-- The counit natural isomorphism from transported fundamental groups to the fundamental groupoid. -/
def fundamentalGroupInclusionCounitIso {X : Type u} [TopologicalSpace X]
    (x : X) [PathConnectedSpace X] :
    fundamentalGroupoidToSingleObj x ⋙
        CategoryTheory.SingleObj.functor (MonoidHom.id (FundamentalGroup X x)) ≅
      𝟭 (FundamentalGroupoid X) := by
  refine NatIso.ofComponents (fun y ↦ basepointPathIso x y.as) ?_
  intro y z f
  change (((basepointPathIso x y.as).hom ≫ f ≫ (basepointPathIso x z.as).inv : FundamentalGroup X x) ≫
      (basepointPathIso x z.as).hom) = (basepointPathIso x y.as).hom ≫ f
  simp [Category.assoc]

/-- The unit natural isomorphism for the basepoint fundamental-group inclusion. -/
def fundamentalGroupInclusionUnitIso {X : Type u} [TopologicalSpace X]
    (x : X) [PathConnectedSpace X] :
    𝟭 (SingleObj (FundamentalGroup X x)) ≅
      CategoryTheory.SingleObj.functor (MonoidHom.id (FundamentalGroup X x)) ⋙
        fundamentalGroupoidToSingleObj x := by
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro _ _ a
  change a ≫ 𝟙 _ = 𝟙 _ ≫
      FundamentalGroup.fromArrow ((basepointPathIso x x).hom ≫ (MonoidHom.id (FundamentalGroup X x)) a ≫
        (basepointPathIso x x).inv)
  simp [basepointPathIsoSelf]

/-- Path connectedness makes the canonical basepoint fundamental-group inclusion an equivalence. -/
theorem fundamentalGroupInclusionIsEquivalence {X : Type u} [TopologicalSpace X]
    (x : X) [PathConnectedSpace X] :
    Functor.IsEquivalence (SingleObj.functor (MonoidHom.id (FundamentalGroup X x))) := by
  exact Functor.IsEquivalence.mk' (fundamentalGroupoidToSingleObj x)
    (fundamentalGroupInclusionUnitIso x) (fundamentalGroupInclusionCounitIso x)

end

end FundamentalGroupoid
