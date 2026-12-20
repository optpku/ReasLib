/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Algebra.Group.Action.End

/-!
# Vertex group actions on functor fibers

A functor `T : B ⥤ Type w` from a groupoid sends each loop at `b` to a
bijection of the fiber `T.obj b`. With the vertex group multiplication given
by categorical composition, `vertexGroupAction` gives a left action by applying
`T` to inverse loops. The endomorphism group `End b` uses the reverse
multiplication convention, so `vertexGroupMulAction` applies `T` directly.
Simp lemmas give the scalar-action formula for each convention.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace CategoryTheory.Functor

variable {B : Type u} [Groupoid.{v} B]

/-- For a functor `T : B ⥤ Type w` and an object `b` of a groupoid, the loop group
`b ⟶ b` acts on the fiber `T.obj b` by applying `T` to inverse loops. -/
noncomputable abbrev vertexGroupAction (T : B ⥤ Type w) (b : B) :
    MulAction (b ⟶ b) (T.obj b) :=
  MulAction.ofEndHom
    { toFun := fun g : b ⟶ b => fun x ↦ T.map g⁻¹ x
      map_one' := by
        funext x
        simp [Function.End.one_def]
      map_mul' := by
        intro g h
        funext x
        change T.map ((g * h)⁻¹) x = T.map g⁻¹ (T.map h⁻¹ x)
        simp }

/-- The scalar action of a loop on `T.obj b` is evaluation of `T.map` at its inverse. -/
@[simp] theorem vertexGroupAction_smul_eq_map_inv (T : B ⥤ Type w) (b : B)
    (g : b ⟶ b) (x : T.obj b) :
    -- Local instance justification (defeq pin): expose the explicit action value in scalar notation.
    letI := vertexGroupAction T b
    g • x = T.map g⁻¹ x := by
  rfl

/-- For a functor `T : B ⥤ Type w` and an object `b`, the endomorphism group `End b`
acts on `T.obj b` by direct evaluation of `T.map`. -/
noncomputable abbrev vertexGroupMulAction (T : B ⥤ Type w) (b : B) :
    MulAction (CategoryTheory.End b) (T.obj b) :=
  MulAction.ofEndHom
    { toFun := fun g x ↦ T.map g.asHom x
      map_one' := by
        change (fun x ↦ T.map (𝟙 b) x) = id
        funext x
        simp
      map_mul' := by
        intro g h
        change
          (fun x ↦ T.map (h.asHom ≫ g.asHom) x) =
            (fun x ↦ T.map g.asHom (T.map h.asHom x))
        funext x
        simp only [Functor.map_comp, types_comp_apply] }

/-- The scalar action of an endomorphism on `T.obj b` is evaluation of `T.map`. -/
@[simp] theorem vertexGroupMulAction_smul_eq_map (T : B ⥤ Type w) (b : B)
    (g : CategoryTheory.End b) (x : T.obj b) :
    -- Local instance justification (defeq pin): expose the explicit action value in scalar notation.
    letI := vertexGroupMulAction T b
    g • x = T.map g.asHom x := by
  rfl

end CategoryTheory.Functor

end
