/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Objects of an orbit covering of a groupoid

The vertex group at `b` acts on arrows `b ⟶ x` by precomposition with inverse
loops. For a subgroup `H` of the vertex group, the objects over `x` are the
`H`-orbits of these arrows. The object type is the dependent sum of these
quotients over all targets, and the projection sends an arrow's orbit to its
target.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {B : Type u} [Groupoid.{v} B]

/-- The vertex group at `b` acts on arrows with source `b` by precomposition with inverse loops. -/
instance orbitCoveringHomMulAction (b x : B) : MulAction (End b) (b ⟶ x) :=
  MulAction.ofEndHom
    { toFun := fun (g : End b) (f : b ⟶ x) ↦ (g⁻¹).asHom ≫ f
      map_one' := by
        funext f
        simp only [inv_one, End.one_asHom, Category.id_comp, Function.End.one_def, id_eq]
      map_mul' := by
        intro g h
        funext f
        change ((g * h)⁻¹).asHom ≫ f = (g⁻¹).asHom ≫ (h⁻¹).asHom ≫ f
        rw [mul_inv_rev, End.mul_asHom, Category.assoc] }

/-- The orbit-covering action evaluates a loop by precomposing with its inverse. -/
@[simp] theorem orbitCoveringHomMulAction_smul (b x : B) (g : End b) (f : b ⟶ x) :
    g • f = (g⁻¹).asHom ≫ f :=
  rfl

/-- The objects of the orbit covering are the Sigma family of orbit quotients of the hom stars. -/
abbrev orbitCoveringObj (b : B) (H : Subgroup (End b)) : Type (max u v) :=
  Σ x : B, MulAction.orbitRel.Quotient H (b ⟶ x)

/-- The first component of an orbit-covering object is its image in the base groupoid. -/
@[simp] theorem orbitCoveringObj_fst (b : B) (H : Subgroup (End b))
    (x : B) (q : MulAction.orbitRel.Quotient H (b ⟶ x)) :
    Sigma.fst ((⟨x, q⟩ : orbitCoveringObj b H)) = x :=
  rfl

/-- The orbit-covering object represented by a hom `f : b ⟶ x`. -/
abbrev orbitCoveringObjOfHom (b : B) (H : Subgroup (End b)) {x : B} (f : b ⟶ x) :
    orbitCoveringObj b H :=
  ⟨x, Quotient.mk'' f⟩

/-- The orbit-covering projection sends an object to its base-groupoid component. -/
abbrev orbitCoveringProjection (b : B) (H : Subgroup (End b)) :
    orbitCoveringObj b H → B :=
  Sigma.fst

/-- The projection of the object represented by `f` is the target of `f`. -/
@[simp] theorem orbitCoveringProjection_ofHom (b : B) (H : Subgroup (End b))
    {x : B} (f : b ⟶ x) :
    orbitCoveringProjection b H (orbitCoveringObjOfHom b H f) = x := rfl

end CategoryTheory

end
