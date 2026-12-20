/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Images of vertex groups under functors

A functor between groupoids induces a homomorphism on the vertex group at each
object. When `f` factors through `p` by a lift taking the chosen object to `e`,
the image of the vertex group under `f` is contained in the image under `p` at
`e`, after transport along the equality of the base objects. Membership in the
transported image is equivalent to membership in the original image after
conjugation by the isomorphism given by that equality.

The module also gives an injective, carrier-preserving map from subgroups of the
vertex group to subgroups of `End`, whose multiplication reverses the order of
composition used in the vertex group.
-/

public section

universe u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory

namespace CategoryTheory.Functor

variable {X : Type u₁} {E : Type u₂} {B : Type u₃}
variable [Groupoid.{v₁} X] [Groupoid.{v₂} E] [Groupoid.{v₃} B]

/-- If `g : X ⥤ E` factors `f : X ⥤ B` through `p : E ⥤ B` and sends `x₀` to the
underlying object of `e₀ : p.Fiber (f.obj x₀)`, then the image of the vertex group at `x₀`
under `f` is contained in the image of the vertex group at `e₀.1` under `p`, transported
along `e₀.2` to the vertex group at `f.obj x₀`. -/
theorem mapVertexGroup_range_le_of_lift {p : E ⥤ B} {f : X ⥤ B} {g : X ⥤ E} (x₀ : X)
    (e₀ : p.Fiber (f.obj x₀)) (hg : g ⋙ p = f) (hg₀ : g.obj x₀ = e₀.1) :
    (Functor.mapVertexGroup f x₀).range ≤
      e₀.2 ▸ (Functor.mapVertexGroup p e₀.1).range := by
  have he₀ : e₀ = ⟨g.obj x₀, congrArg (fun k : X ⥤ B ↦ k.obj x₀) hg⟩ := by
    apply Subtype.ext
    exact hg₀.symm
  cases he₀
  cases hg
  intro γ hγ
  rcases hγ with ⟨δ, rfl⟩
  exact ⟨g.map δ, rfl⟩

/-- A loop belongs to the transported image of the vertex group if and only if
conjugating it back along the object equality gives a loop in the original image. -/
theorem mem_transport_mapVertexGroup_range_iff {p : E ⥤ B} {e : E} {b : B}
    (h : p.obj e = b) (δ : b ⟶ b) :
    δ ∈ h ▸ (Functor.mapVertexGroup p e).range ↔
      eqToHom h ≫ δ ≫ eqToHom h.symm ∈ (Functor.mapVertexGroup p e).range := by
  cases h
  simp

end CategoryTheory.Functor

namespace CategoryTheory

variable {B : Type u₃} [Groupoid.{v₃} B]

/-- A subgroup of the vertex group at `b` determines a subgroup of the reversed
endomorphism group `End b` on the same carrier. -/
@[expose] def loopSubgroupToEndSubgroup (b : B) (K : Subgroup (b ⟶ b)) : Subgroup (End b) where
  carrier := {f | f.asHom ∈ K}
  one_mem' := by
    change (1 : b ⟶ b) ∈ K
    exact K.one_mem
  mul_mem' := by
    intro f g hf hg
    change g.asHom * f.asHom ∈ K
    exact K.mul_mem hg hf
  inv_mem' := by
    intro f hf
    change f.asHom⁻¹ ∈ K
    exact K.inv_mem hf

/-- The carrier-preserving passage from loop subgroups to `End`
subgroups is injective. -/
theorem loopSubgroupToEndSubgroup_injective
    (b : B) :
    Function.Injective (loopSubgroupToEndSubgroup b) := by
  intro A C hAC
  ext γ
  change End.of γ ∈ loopSubgroupToEndSubgroup b A ↔ End.of γ ∈ loopSubgroupToEndSubgroup b C
  exact Iff.of_eq (congrArg (fun K : Subgroup (End b) ↦ End.of γ ∈ K) hAC)

end CategoryTheory

end
