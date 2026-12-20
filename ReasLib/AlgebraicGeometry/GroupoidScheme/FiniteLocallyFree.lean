/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Finite
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Point
public import ReasLib.Topology.CompactOpen.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations

/-!
# Finite locally free groupoid schemes

This module gives the decomposition of a groupoid scheme by the positive ranks of its
finite locally free source and target maps.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The previously constructed orbit saturations up to stage `n`. -/
private abbrev previousOrbitSaturations {S : Scheme.{u}} (G : GroupoidScheme S)
    (W : ℕ → Scheme.Opens G.U.left) (n : ℕ) : Set G.U.left :=
  ⋃ r < n, G.t.left '' (G.s.left ⁻¹' closure (W r : Set G.U.left))

/-- The recursive orbit saturations split into the previous stages and the new `n`th stage. -/
private lemma previousOrbitSaturations_succ {S : Scheme.{u}} (G : GroupoidScheme S)
    (W : ℕ → Scheme.Opens G.U.left) (n : ℕ) :
    previousOrbitSaturations G W (n + 1) =
      previousOrbitSaturations G W n ∪
        G.t.left '' (G.s.left ⁻¹' closure (W n : Set G.U.left)) := by
  ext x
  simp only [previousOrbitSaturations, Set.mem_iUnion, Set.mem_union, Set.mem_image,
    Set.mem_preimage]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact Or.inl ⟨i, hi', y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨i, hi, y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨i, Nat.lt_succ_of_lt hi, y, hy, rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, y, hy, rfl⟩

/-- If the complement of `T` is already contained in `C`, then removing `T ∪ C` leaves only
points of `T`. -/
private lemma compl_union_subset_of_compl_subset {X : Type*} {T C : Set X}
    (h : Tᶜ ⊆ C) : (T ∪ C)ᶜ ⊆ T := by
  -- Proof comment: a point outside `T ∪ C` cannot lie outside `T`, because the covering
  -- hypothesis would then force it into `C`.
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
  by_contra hxT
  exact hx.2 (h hxT)

/-- The candidate ambient set for the `n`th rank stage removes the next closed stage and the
previous orbit saturations. -/
private def stageAmbientSet {S : Scheme.{u}} (G : GroupoidScheme S)
    (ZStage : ℕ →o Scheme.IdealSheafData G.U.left) (W : ℕ → Scheme.Opens G.U.left)
    (n : ℕ) : Set G.U.left :=
  ((((ZStage (n + 1)).support : Set G.U.left) ∪ previousOrbitSaturations G W n)ᶜ)

/-- The previous orbit saturations up to stage `n` only depend on the earlier stages. -/
private lemma previousOrbitSaturations_congr {S : Scheme.{u}} (G : GroupoidScheme S)
    {W W' : ℕ → Scheme.Opens G.U.left} {n : ℕ}
    (hWW' : ∀ r < n, W r = W' r) :
    previousOrbitSaturations G W n = previousOrbitSaturations G W' n := by
  -- Proof comment: the defining union only ranges over indices `r < n`, so equality on those
  -- earlier stages identifies the whole saturation set.
  ext x
  simp only [previousOrbitSaturations, Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, y, ?_, rfl⟩
    simpa [hWW' r hr] using hy
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, y, ?_, rfl⟩
    simpa [hWW' r hr] using hy

end AlgebraicGeometry.GroupoidScheme
