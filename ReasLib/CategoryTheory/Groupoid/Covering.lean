/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsConnected

/-!
# Covering functors of groupoids

A covering functor of groupoids is surjective on objects and gives a bijection on each
outgoing star, the set of arrows with a fixed source. It therefore induces an injective
homomorphism on each vertex group. A covering is regular at a chosen object when the
image of this homomorphism is normal, and universal there when the image is trivial.

A functor between two coverings of the same base is itself a covering if the triangle
commutes strictly and the target groupoid is preconnected.
-/

public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

namespace Functor

variable {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]

/-- A covering functor of groupoids is surjective on objects and induces a
bijection from each star `Under e` to the star `Under (p.obj e)` via
the canonical functor `Under.post p`. -/
class IsCovering (p : E ⥤ B) : Prop where
  /-- A covering functor is surjective on objects. -/
  obj_surjective : Function.Surjective p.obj
  /-- A covering functor is bijective on the canonical star map at every object. -/
  star_bijective (e : E) : Function.Bijective ((Under.post p : Under e ⥤ Under (p.obj e)).obj)

/-- The identity functor on a groupoid is a covering functor. -/
instance (C : Type u₁) [Groupoid.{v₁} C] : IsCovering (𝟭 C) where
  obj_surjective c := ⟨c, rfl⟩
  star_bijective e := by
    have hfun : ((Under.post (𝟭 C) : Under e ⥤ Under e).obj) = id := by
      funext Y
      simp only [Under.post]
      cases Y
      rfl
    rw [hfun]
    exact Function.bijective_id

namespace IsCovering

variable {p : E ⥤ B}

/-- A covering functor of groupoids induces an injective homomorphism on the vertex group
at every object. -/
theorem mapVertexGroup_injective (hp : Functor.IsCovering p) (e : E) :
    Function.Injective (Functor.mapVertexGroup p e) := by
  -- View two loops with the same image as objects of the star `Under e`.
  -- Injectivity of the induced star map forces those objects, hence the loops, to agree.
  intro γ δ hγδ
  have hUnder :
      (Under.post p).obj (Under.mk γ) = (Under.post p).obj (Under.mk δ) :=
    congrArg Under.mk hγδ
  have hEq : Under.mk γ = Under.mk δ := (hp.star_bijective e).injective hUnder
  cases hEq
  rfl

end IsCovering

/-- A functor of groupoids is regular at `e` if it is a covering functor and the image of
the induced homomorphism on the vertex group at `e` is normal in the vertex group at
`p.obj e`. -/
@[expose] def IsRegularCovering (p : E ⥤ B) (e : E) : Prop :=
  Functor.IsCovering p ∧ (Functor.mapVertexGroup p e).range.Normal

namespace IsRegularCovering

variable {p : E ⥤ B} {e : E}

/-- A regular covering functor is, in particular, a covering functor. -/
theorem isCovering (hp : IsRegularCovering p e) : Functor.IsCovering p :=
  hp.1

/-- For a regular covering functor at `e`, the image of the induced vertex-group
homomorphism at `e` is normal. -/
theorem normal_mapVertexGroup_range (hp : IsRegularCovering p e) :
    (Functor.mapVertexGroup p e).range.Normal :=
  hp.2

end IsRegularCovering

/-- A functor of groupoids is universal at `e` if it is a covering functor and the image of
the induced homomorphism on the vertex group at `e` is the trivial subgroup of the vertex
group at `p.obj e`. -/
@[expose] def IsUniversalCovering (p : E ⥤ B) (e : E) : Prop :=
  Functor.IsCovering p ∧ (Functor.mapVertexGroup p e).range = ⊥

namespace IsUniversalCovering

variable {p : E ⥤ B} {e : E}

/-- A universal covering functor is, in particular, a covering functor. -/
theorem isCovering (hp : IsUniversalCovering p e) : Functor.IsCovering p :=
  hp.1

/-- For a universal covering functor at `e`, the image of the induced vertex-group
homomorphism at `e` is trivial. -/
theorem mapVertexGroup_range_eq_bot (hp : IsUniversalCovering p e) :
    (Functor.mapVertexGroup p e).range = ⊥ :=
  hp.2

/-- A universal covering functor is regular at the chosen object because the trivial
subgroup is normal. -/
theorem isRegularCovering (hp : IsUniversalCovering p e) : IsRegularCovering p e := by
  refine ⟨hp.isCovering, ?_⟩
  rw [hp.mapVertexGroup_range_eq_bot]
  exact (Subgroup.normal_bot : (⊥ : Subgroup (p.obj e ⟶ p.obj e)).Normal)

end IsUniversalCovering

end Functor

namespace Functor.IsCovering

universe u v

variable {E E' B : Type u} [Groupoid.{v} E] [Groupoid.{v} E'] [Groupoid.{v} B]
variable [CategoryTheory.IsPreconnected E']
variable {p : E ⥤ B} {p' : E' ⥤ B}

/-- A functor between two covering functors over the same base groupoid is a covering
when its target groupoid is preconnected and the triangle commutes strictly. -/
theorem of_map_of_coverings (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p')
    (g : E ⥤ E') (hg : g ⋙ p' = p) :
    Functor.IsCovering g := by
  cases hg
  refine ⟨?_, ?_⟩
  · intro e'
    obtain ⟨e, he⟩ := hp.obj_surjective (p'.obj e')
    let α : g.obj e ⟶ e' :=
      Classical.choice (CategoryTheory.nonempty_hom_of_preconnected_groupoid (g.obj e) e')
    obtain ⟨x, hx⟩ := (hp.star_bijective e).surjective (Under.mk (p'.map α))
    have hxg : (Under.post g).obj x = Under.mk α := by
      apply (hp'.star_bijective (g.obj e)).injective
      dsimp [Under.post, Functor.comp] at hx ⊢
      exact hx
    refine ⟨x.right, ?_⟩
    simpa using congrArg (fun u : Under (g.obj e) ↦ u.right) hxg
  · intro e
    refine ⟨?_, ?_⟩
    · intro u v h
      obtain ⟨_, fu, rfl⟩ := Under.mk_surjective u
      obtain ⟨_, fv, rfl⟩ := Under.mk_surjective v
      apply (hp.star_bijective e).injective
      have h' := congrArg (fun x ↦ (Under.post p').obj x) h
      dsimp [Under.post, Functor.comp] at h' ⊢
      exact h'
    · intro y
      obtain ⟨_, fy, rfl⟩ := Under.mk_surjective y
      obtain ⟨x, hx⟩ := (hp.star_bijective e).surjective (Under.mk (p'.map fy))
      refine ⟨x, ?_⟩
      apply (hp'.star_bijective (g.obj e)).injective
      dsimp [Under.post, Functor.comp] at hx ⊢
      exact hx

end Functor.IsCovering

end CategoryTheory
