/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.GroupoidAction.Transitivity
public import Mathlib.CategoryTheory.Skeletal
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Endomorphism

/-!
# Restriction of groupoid actions to a skeleton

A set-valued functor on a groupoid is transitive when the vertex group acts
transitively on each fiber. Restriction along an equivalence of groupoids
preserves and reflects transitivity. Full faithfulness identifies the vertex
groups at each object and its image, and essential surjectivity lets us
transport the fiber action to any object of the target groupoid.

In particular, precomposition with a skeleton inclusion induces an equivalence
of the categories of set-valued functors and preserves and reflects transitivity.
-/

public section

universe u₁ u₂ v

namespace CategoryTheory

namespace Functor

/-- Restriction along an equivalence of groupoids preserves and reflects transitivity of set-valued
functors. -/
theorem isTransitive_iff_comp_of_isEquivalence
    {C : Type*} [Groupoid C] {D : Type*} [Groupoid D]
    (F : C ⥤ D) [F.IsEquivalence] (T : D ⥤ Type v) :
    IsTransitive T ↔ IsTransitive (F ⋙ T) := by
  rw [Functor.isTransitive_iff_forall_vertexGroupMulAction_isTransitive,
    Functor.isTransitive_iff_forall_vertexGroupMulAction_isTransitive]
  let e := F.asEquivalence
  let hF : F.FullyFaithful := .ofFullyFaithful F
  have hcomp (c : C) :
      @MulAction.IsTransitive (End c) ((F ⋙ T).obj c)
          (vertexGroupMulAction (F ⋙ T) c).toSMul ↔
        @MulAction.IsTransitive (End (F.obj c)) (T.obj (F.obj c))
          (vertexGroupMulAction T (F.obj c)).toSMul := by
    exact @MulAction.isTransitive_iff_of_mulEquiv (End c) _ (End (F.obj c)) _
      ((F ⋙ T).obj c) (vertexGroupMulAction (F ⋙ T) c)
      (T.obj (F.obj c)) (vertexGroupMulAction T (F.obj c))
      (hF.mulEquivEnd c) (Equiv.refl _) (fun _ _ ↦ rfl)
  constructor
  · intro hT c
    exact (hcomp c).mpr (hT (F.obj c))
  · intro hFT d
    let c := e.inverse.obj d
    let i : F.obj c ≅ d := e.counitIso.app d
    exact (vertexGroupMulAction_isTransitive_iff_of_iso T i).mp
      ((hcomp c).mp (hFT c))

end Functor

namespace IsSkeletonOf

variable {G : Type u₁} [Groupoid.{v} G]
variable {B : Type u₂} [Groupoid.{v} B]
variable {ι : G ⥤ B}

/-- Restriction along a skeleton inclusion `ι : G ⥤ B` identifies `B`-sets with
`G`-sets by making precomposition with `ι` an equivalence of functor categories. -/
-- A skeleton inclusion is an equivalence by `hι.eqv`, and precomposition with an
-- equivalence is again an equivalence by the standard `whiskeringLeft` functor-category API.
theorem restriction_isEquivalence (hι : IsSkeletonOf B G ι) :
    Functor.IsEquivalence ((Functor.whiskeringLeft G B (Type v)).obj ι) := by
  exact (Equivalence.congrLeft (@Functor.asEquivalence _ _ _ _ ι hι.eqv)).isEquivalence_inverse

/-- Restriction along a skeleton inclusion preserves and reflects transitivity of groupoid actions
on sets. -/
-- A quasi-inverse to the skeleton inclusion transports points and loops between `G` and `B`;
-- the orbit condition on each fiber is unchanged under these identifications.
theorem isTransitive_iff_comp
    (hι : IsSkeletonOf B G ι) (T : B ⥤ Type v) :
    Functor.IsTransitive T ↔ Functor.IsTransitive (ι ⋙ T) := by
  exact @Functor.isTransitive_iff_comp_of_isEquivalence _ _ _ _ ι hι.eqv T

end IsSkeletonOf

end CategoryTheory
