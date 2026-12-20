/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.GroupoidAction
public import ReasLib.Algebra.GroupAction.Transitivity
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Conj

/-!
# Transitive groupoid actions

A functor from a groupoid to types is transitive when the action of each vertex
group on its fiber has a single nonempty orbit. The defining action applies the
functor to inverse loops. Inversion of orbit witnesses shows that the direct
action of `End b` on the fiber at `b` gives the same transitivity condition.

An isomorphism between objects conjugates their vertex groups and induces an
equivariant equivalence of fibers. For a connected groupoid this makes
transitivity equivalent to transitivity on the fiber at any chosen object.
-/

universe u v

open CategoryTheory

namespace CategoryTheory.Functor

variable {B : Type u} [Groupoid.{v} B]

/-- A functor from a groupoid to types is transitive if the vertex group at every object
acts transitively on its fiber by applying the functor to inverse loops. -/
@[expose] public def IsTransitive (T : B ⥤ Type v) : Prop :=
  ∀ b : B, @MulAction.IsTransitive (b ⟶ b) (T.obj b) (vertexGroupAction T b).toSMul

/-- Transitivity of the inverse-loop action on the fiber over a fixed object. -/
private abbrev VertexGroupActionTransitive (T : B ⥤ Type v) (b : B) : Prop :=
  @MulAction.IsTransitive (b ⟶ b) (T.obj b) (vertexGroupAction T b).toSMul

/-- Transitivity of the direct endomorphism action on the fiber over a fixed object. -/
private abbrev VertexGroupMulActionTransitive (T : B ⥤ Type v) (b : B) : Prop :=
  @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul

/-- An equivariant equivalence of acting groups and fibers carries a
transitive action to a transitive action. -/
private theorem isTransitive_of_equivariant_equiv
    {H : Type*} [Group H] {K : Type*} [Group K]
    {X : Type*} [MulAction H X] {Y : Type*} [MulAction K Y]
    (eH : H ≃* K) (eX : X ≃ Y)
    (hcompat : ∀ g x, eX (g • x) = eH g • eX x)
    (h : MulAction.IsTransitive H X) :
    MulAction.IsTransitive K Y := by
  rcases MulAction.isTransitive_iff_nonempty_pretransitive.mp h with ⟨hX, hpre⟩
  let f : X →ₑ[eH] Y :=
    { toFun := eX
      map_smul' := hcompat }
  have hf : Function.Bijective f := eX.bijective
  -- Move the nonemptiness and orbit condition across the equivariant bijection.
  refine MulAction.isTransitive_iff_nonempty_pretransitive.mpr ⟨hX.map eX, ?_⟩
  exact (MulAction.isPretransitive_congr eH.surjective hf).mp hpre

/-- Inverting an inverse-loop orbit witness gives a witness for the direct endomorphism action. -/
private theorem vertexGroupMulAction_exists_of_vertexGroupAction_exists
    (T : B ⥤ Type v) (b : B) (x y : T.obj b)
    (h : ∃ g : b ⟶ b, (vertexGroupAction T b).smul g x = y) :
    ∃ g : End b, (vertexGroupMulAction T b).smul g x = y := by
  rcases h with ⟨g, hg⟩
  refine ⟨End.of g⁻¹, ?_⟩
  exact (vertexGroupMulAction_smul_eq_map T b (End.of g⁻¹) x).trans
    ((vertexGroupAction_smul_eq_map_inv T b g x).symm.trans hg)

/-- Inverting a direct endomorphism orbit witness gives a witness for the inverse-loop action. -/
private theorem vertexGroupAction_exists_of_vertexGroupMulAction_exists
    (T : B ⥤ Type v) (b : B) (x y : T.obj b)
    (h : ∃ g : End b, (vertexGroupMulAction T b).smul g x = y) :
    ∃ g : b ⟶ b, (vertexGroupAction T b).smul g x = y := by
  rcases h with ⟨g, hg⟩
  refine ⟨g.asHom⁻¹, (vertexGroupAction_smul_eq_map_inv T b _ x).trans ?_⟩
  change T.map (g.asHom⁻¹⁻¹) x = y
  simpa only [inv_inv] using (vertexGroupMulAction_smul_eq_map T b g x).symm.trans hg

/-- On each fiber, the inverse-loop action is transitive exactly when the direct
endomorphism action is transitive. -/
public theorem vertexGroupAction_isTransitive_iff_vertexGroupMulAction_isTransitive
    (T : B ⥤ Type v) (b : B) :
    @MulAction.IsTransitive (b ⟶ b) (T.obj b) (vertexGroupAction T b).toSMul ↔
      @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul := by
  have hLoop : VertexGroupActionTransitive T b ↔
      Nonempty (T.obj b) ∧ @MulAction.IsPretransitive (b ⟶ b) (T.obj b)
        (vertexGroupAction T b).toSMul :=
    @MulAction.isTransitive_iff_nonempty_pretransitive _ _ _ (vertexGroupAction T b)
  have hEnd : VertexGroupMulActionTransitive T b ↔
      Nonempty (T.obj b) ∧ @MulAction.IsPretransitive (End b) (T.obj b)
        (vertexGroupMulAction T b).toSMul :=
    @MulAction.isTransitive_iff_nonempty_pretransitive _ _ _ (vertexGroupMulAction T b)
  constructor
  · intro h
    obtain ⟨hx, hpre⟩ := hLoop.mp h
    refine hEnd.mpr ⟨hx, ?_⟩
    obtain ⟨x₀⟩ := hx
    apply (@MulAction.isPretransitive_iff_base _ _ _ (vertexGroupMulAction T b) x₀).mpr
    intro y
    exact vertexGroupMulAction_exists_of_vertexGroupAction_exists T b x₀ y
      ((@MulAction.isPretransitive_iff_base _ _ _ (vertexGroupAction T b) x₀).mp hpre y)
  · intro h
    obtain ⟨hx, hpre⟩ := hEnd.mp h
    refine hLoop.mpr ⟨hx, ?_⟩
    obtain ⟨x₀⟩ := hx
    apply (@MulAction.isPretransitive_iff_base _ _ _ (vertexGroupAction T b) x₀).mpr
    intro y
    exact vertexGroupAction_exists_of_vertexGroupMulAction_exists T b x₀ y
      ((@MulAction.isPretransitive_iff_base _ _ _ (vertexGroupMulAction T b) x₀).mp hpre y)

/-- An isomorphism of objects transports transitivity of the
`End`-based vertex-group action between the two fibers. -/
public theorem vertexGroupMulAction_isTransitive_iff_of_iso
    (T : B ⥤ Type v) {b b' : B} (i : b ≅ b') :
    @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul ↔
      @MulAction.IsTransitive (End b') (T.obj b') (vertexGroupMulAction T b').toSMul := by
  constructor
  · intro h
    -- Transport both loops and points along the isomorphism `i`.
    exact @isTransitive_of_equivariant_equiv (End b) _ (End b') _
      (T.obj b) (vertexGroupMulAction T b) (T.obj b') (vertexGroupMulAction T b')
      i.conj (T.mapIso i).toEquiv
      (fun g x ↦ by
        change
          T.map i.hom (T.map g.asHom x) =
            T.map (i.inv ≫ g.asHom ≫ i.hom) (T.map i.hom x)
        have hi : T.map i.inv (T.map i.hom x) = x := by
          rw [← T.map_comp_apply]
          simp
        rw [T.map_comp_apply, T.map_comp_apply]
        rw [hi])
      h
  · intro h
    -- Apply the same transport argument to the inverse isomorphism.
    exact @isTransitive_of_equivariant_equiv (End b') _ (End b) _
      (T.obj b') (vertexGroupMulAction T b') (T.obj b) (vertexGroupMulAction T b)
      i.symm.conj (T.mapIso i.symm).toEquiv
      (fun g x ↦ by
        change
          T.map i.inv (T.map g.asHom x) =
            T.map (i.hom ≫ g.asHom ≫ i.inv) (T.map i.inv x)
        have hi : T.map i.hom (T.map i.inv x) = x := by
          rw [← T.map_comp_apply]
          simp
        rw [T.map_comp_apply, T.map_comp_apply]
        rw [hi])
      h

/-- In a connected groupoid, transitivity of the direct endomorphism action at one
object gives transitivity at every object. -/
public theorem forall_vertexGroupMulAction_isTransitive_of_isConnected [CategoryTheory.IsConnected B]
    (T : B ⥤ Type v) (b₀ : B) :
    @MulAction.IsTransitive (End b₀) (T.obj b₀) (vertexGroupMulAction T b₀).toSMul →
    ∀ b : B, @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul := by
  intro hb₀ b
  -- Connectedness supplies a morphism from `b₀` to `b`, hence an isomorphism in the groupoid.
  obtain ⟨f⟩ := CategoryTheory.nonempty_hom_of_preconnected_groupoid b₀ b
  let i : b₀ ≅ b := (Groupoid.isoEquivHom _ _).symm f
  exact (vertexGroupMulAction_isTransitive_iff_of_iso T i).mp hb₀

/-- A functor from a groupoid to types is transitive exactly when the direct endomorphism
action on every fiber is transitive. -/
public theorem isTransitive_iff_forall_vertexGroupMulAction_isTransitive (T : B ⥤ Type v) :
    IsTransitive T ↔
      ∀ b : B,
        @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul := by
  constructor
  · intro hT b
    -- Rewrite the defining pointwise condition through the `End`-action bridge.
    exact (vertexGroupAction_isTransitive_iff_vertexGroupMulAction_isTransitive T b).mp (hT b)
  · intro hT b
    -- Rewrite back objectwise to recover the original source-facing condition.
    exact (vertexGroupAction_isTransitive_iff_vertexGroupMulAction_isTransitive T b).mpr (hT b)

/-- For a connected groupoid, transitivity of a functor can be checked at a single object via the
canonical vertex-group action on that fiber. -/
-- Proof sketch: use connectedness to choose a zigzag, hence an isomorphism in the groupoid,
-- from the chosen base object `b₀` to any `b`; transport points and the orbit condition along
-- `T.map` of that isomorphism to transfer transitivity between the two fibers.
public theorem isTransitive_iff_at_object [CategoryTheory.IsConnected B]
    (T : B ⥤ Type v) (b₀ : B) :
    IsTransitive T ↔
      @MulAction.IsTransitive (b₀ ⟶ b₀) (T.obj b₀) (vertexGroupAction T b₀).toSMul := by
  constructor
  · intro hT
    -- Specialize the global transitivity condition to `b₀` after rewriting via `End b₀`.
    have hAll :
        ∀ b : B,
          @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul :=
      (isTransitive_iff_forall_vertexGroupMulAction_isTransitive T).mp hT
    exact (vertexGroupAction_isTransitive_iff_vertexGroupMulAction_isTransitive T b₀).mpr
      (hAll b₀)
  · intro hb₀
    -- Convert the base-object hypothesis to the `End`-action and propagate it by connectedness.
    have hb₀' :
        @MulAction.IsTransitive (End b₀) (T.obj b₀) (vertexGroupMulAction T b₀).toSMul :=
      (vertexGroupAction_isTransitive_iff_vertexGroupMulAction_isTransitive T b₀).mp hb₀
    have hAll :
        ∀ b : B,
          @MulAction.IsTransitive (End b) (T.obj b) (vertexGroupMulAction T b).toSMul :=
      forall_vertexGroupMulAction_isTransitive_of_isConnected T b₀ hb₀'
    exact (isTransitive_iff_forall_vertexGroupMulAction_isTransitive T).mpr hAll

end CategoryTheory.Functor
