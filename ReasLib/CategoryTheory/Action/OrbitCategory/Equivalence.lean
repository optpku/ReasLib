/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Action.OrbitCategory
import ReasLib.Algebra.Group.Action.QuotientStabilizer

/-!
# The orbit category and transitive group actions

The functor `toTransitiveGSet` sends a subgroup `H` to the left coset
action on `G ⧸ H` and sends each orbit morphism to its underlying
equivariant map. It is fully faithful because morphisms on both sides
are equivariant maps of the same coset spaces.

For a point `a` in a transitive `G`-set, sending the coset of `g`
modulo the stabilizer of `a` to `g • a` gives an equivariant isomorphism.
This gives essential surjectivity and establishes the equivalence.
-/

@[expose] public section

universe u

namespace CategoryTheory.OrbitCategory

variable (G : Type u) [Group G]

/-- Realize each orbit object `H` as the bundled action on `G ⧸ H` and each orbit morphism
as the same equivariant map of coset spaces. -/
def toAction : O(G) ⥤ Action (Type u) G where
  obj H := Action.ofMulAction G (G ⧸ H)
  map {H K} f :=
    { hom := TypeCat.ofHom f.toFun
      comm := fun g ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        exact f.map_smul' g x }
  map_id H := by
    apply Action.hom_ext
    rfl
  map_comp f g := by
    apply Action.hom_ext
    rfl

/-- The canonical functor from the orbit category to the full subcategory of transitive
`G`-sets. -/
abbrev toTransitiveGSet :
    O(G) ⥤ ObjectProperty.FullSubcategory
      (fun A : Action (Type u) G ↦ MulAction.IsTransitive G (ToType A)) :=
  ObjectProperty.lift
    (fun A : Action (Type u) G ↦ MulAction.IsTransitive G (ToType A))
    (toAction G)
    (fun H ↦ orbitCategory_obj_isTransitive G H)

/-- The underlying action of an orbit object's image is the left coset action. -/
@[simp] theorem toTransitiveGSet_obj_obj (H : O(G)) :
    ((toTransitiveGSet G).obj H).obj = Action.ofMulAction G (G ⧸ H) :=
  rfl

/-- The image of an orbit morphism acts by the original equivariant function. -/
@[simp] theorem toTransitiveGSet_map_hom_apply {H K : O(G)} (f : H ⟶ K) (x : G ⧸ H) :
    ((toTransitiveGSet G).map f).hom.hom x = f.toFun x :=
  rfl

/-- An equivariant map between quotient actions is a morphism in the orbit category. -/
private def actionHomToOrbitMorphism {H K : O(G)}
    (φ : Action.ofMulAction G (G ⧸ H) ⟶ Action.ofMulAction G (G ⧸ K)) : H ⟶ K where
  toFun x := φ.hom x
  map_smul' g x := by
    exact congrArg (fun k ↦ k x) (φ.comm g)

/-- A pretransitive bundled action is isomorphic to the quotient by the stabilizer of a
chosen point `a`, via the map sending the coset of `g` to `g • a`. -/
private noncomputable def quotientStabilizerActionIso
    {A : Action (Type u) G} (a : ToType A) [MulAction.IsPretransitive G (ToType A)] :
    Action.ofMulAction G (G ⧸ MulAction.stabilizer G a) ≅ A := by
  refine Action.mkIso
    (quotientStabilizerEquivOfIsPretransitive (G := G) (S := ToType A) a).toIso ?_
  intro g
  apply ConcreteCategory.hom_ext
  intro x
  exact quotientStabilizerEquivOfIsPretransitive_equivariant (G := G) (S := ToType A) a g x

/-- Every transitive bundled action is isomorphic in the full subcategory of transitive actions
to the quotient by the stabilizer of one of its points. -/
private theorem transitiveActionIsoQuotientStabilizer
    (A : ObjectProperty.FullSubcategory
      (fun X : Action (Type u) G ↦ MulAction.IsTransitive G (ToType X))) :
    ∃ H : O(G), Nonempty ((toTransitiveGSet G).obj H ≅ A) := by
  obtain ⟨⟨a⟩, hpre⟩ := MulAction.isTransitive_iff_nonempty_pretransitive.mp A.property
  refine ⟨ofSubgroup (MulAction.stabilizer G a), ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact @quotientStabilizerActionIso G _ A.obj a hpre

/-- The orbit category is equivalent to the full subcategory of transitive `G`-sets via
the functor sending each subgroup to its left coset action. -/
instance isEquivalence_toTransitiveGSet : Functor.IsEquivalence (toTransitiveGSet G) where
  faithful := {
    map_injective := by
      intro H K f g h
      apply MulActionHom.ext
      intro x
      exact congrArg (fun k ↦ k.hom.hom x) h }
  full := {
    map_surjective := by
      intro H K φ
      refine ⟨actionHomToOrbitMorphism G φ.hom, ?_⟩
      apply ObjectProperty.hom_ext
      apply Action.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      rfl }
  essSurj := ⟨transitiveActionIsoQuotientStabilizer G⟩

end CategoryTheory.OrbitCategory
