/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc

/-!
# Stability of standard fpqc covers

Standard fpqc covers of affine schemes are stable under singleton
isomorphisms, dependent composition, and pullback.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SemiRepresentableFamily.Over

universe u

namespace AlgebraicGeometry.StandardFpqcCover

/-- The singleton family associated to an isomorphism onto an affine scheme,
as a standard fpqc cover. -/
noncomputable def singletonOfIsIso {T T' : Scheme.{u}} [IsAffine T]
    (f : T' ⟶ T) [IsIso f] : StandardFpqcCover T where
    isAffineTarget := inferInstance
    n := 1
    U := fun _ ↦ T'
    map := fun _ ↦ f
    isAffine := fun _ ↦ IsAffine.of_isIso f
    flat := fun _ ↦ inferInstanceAs (Flat f)
    cover := fun t ↦
      ⟨0, inv f t, by simp [← Scheme.Hom.comp_apply]⟩

/-- Dependent composition of standard fpqc covers, canonically reindexed by a
finite ordinal. -/
noncomputable def comp {T : Scheme.{u}} (cover : StandardFpqcCover T)
    (refinement : ∀ i : Fin cover.n, StandardFpqcCover (cover.U i)) :
    StandardFpqcCover T :=
  let e : Fin (∑ i : Fin cover.n, (refinement i).n) ≃
      Sigma fun i : Fin cover.n ↦ Fin (refinement i).n :=
    finSigmaFinEquiv.symm
  { isAffineTarget := cover.isAffineTarget
    n := ∑ i, (refinement i).n
    U := fun k ↦ (refinement (e k).1).U (e k).2
    map := fun k ↦ (refinement (e k).1).map (e k).2 ≫ cover.map (e k).1
    isAffine := fun k ↦
      (refinement (e k).1).isAffine (e k).2
    flat := fun k ↦
      @Flat.comp _ _ _ ((refinement (e k).1).map (e k).2) (cover.map (e k).1)
        ((refinement (e k).1).flat (e k).2) (cover.flat (e k).1)
    cover := by
      intro t
      obtain ⟨i, y, hy⟩ := cover.cover t
      obtain ⟨j, z, hz⟩ := (refinement i).cover y
      obtain ⟨k, hk⟩ := e.surjective ⟨i, j⟩
      refine ⟨k, ?_⟩
      change t ∈ Set.range ((refinement (e k).1).map (e k).2 ≫ cover.map (e k).1)
      rw [hk]
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩ }

/-- Pulling a standard fpqc cover back to an affine scheme gives a standard
fpqc cover with the same finite index type. -/
noncomputable def pullback {T T' : Scheme.{u}} [IsAffine T']
    (cover : StandardFpqcCover T) (f : T' ⟶ T) : StandardFpqcCover T' :=
  { isAffineTarget := inferInstance
    n := cover.n
    U := fun i ↦ Limits.pullback f (cover.map i)
    map := fun i ↦ Limits.pullback.fst f (cover.map i)
    isAffine := fun i ↦
      @Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine T' (cover.U i) T f (cover.map i)
        inferInstance (cover.isAffine i) cover.isAffineTarget
    flat := fun i ↦ by
      letI : Flat (cover.map i) := cover.flat i
      exact inferInstanceAs (Flat (Limits.pullback.fst f (cover.map i)))
    cover := by
      intro t
      obtain ⟨i, y, hy⟩ := cover.cover (f t)
      obtain ⟨z, hz, _⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := f) (g := cover.map i) t y hy.symm
      exact ⟨i, z, hz⟩ }

end AlgebraicGeometry.StandardFpqcCover
