module

public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fintype.EquivFin

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen
-/

/-! # Simplices in convex sets and affine dimension -/

@[expose] public section

open scoped BigOperators

/-- If `{b_0, b_1, ..., b_m}` is affinely independent, its convex hull is
called an `m`-dimensional simplex and `b_0, ..., b_m` are the vertices of the simplex. -/
def IsSimplex (n m : Nat) (P : Set (Fin n → Real)) : Prop :=
  ∃ b : Fin (m + 1) → Fin n → Real, AffineIndependent Real b ∧
    P = convexHull Real (Set.range b)

/-- A set is an `m`-dimensional simplex exactly when it is the closed interior of an
affine simplex with `m + 1` vertices. -/
theorem isSimplex_iff_exists_closedInterior (n m : Nat) (P : Set (Fin n → ℝ)) :
    IsSimplex n m P ↔ ∃ s : Affine.Simplex ℝ (Fin n → ℝ) m, P = s.closedInterior := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    let s : Affine.Simplex ℝ (Fin n → ℝ) m := ⟨b, hb⟩
    exact ⟨s, s.convexHull_eq_closedInterior⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.points, s.independent, s.convexHull_eq_closedInterior.symm⟩

/-- Any simplex contained in `C` has dimension at most `polyhedronDim C`. -/
lemma simplex_dim_le_convexSetDim (n : Nat) (C : Set (Fin n → Real)) :
    ∀ m P, P ⊆ C → IsSimplex n m P → m ≤ polyhedronDim C := by
  classical
  intro m P hPC hsimplex
  rcases hsimplex with ⟨b, hb_ind, rfl⟩
  have hsubset' : Set.range b ⊆ convexHull Real (Set.range b) := by
    simpa using (subset_convexHull (𝕜:=Real) (s:=Set.range b))
  have hsubset : Set.range b ⊆ C := by
    intro x hx
    exact hPC (hsubset' hx)
  have hcard_le :
      m + 1 ≤ Module.finrank Real (vectorSpan Real (Set.range b)) + 1 := by
    simpa using (AffineIndependent.card_le_finrank_succ (k:=Real) (p:=b) hb_ind)
  have hle' : m ≤ Module.finrank Real (vectorSpan Real (Set.range b)) := by
    exact Nat.le_of_succ_le_succ hcard_le
  have hspan_le : vectorSpan Real (Set.range b) ≤ vectorSpan Real C :=
    vectorSpan_mono (k:=Real) hsubset
  have hle : m ≤ Module.finrank Real (vectorSpan Real C) :=
    le_trans hle' (Submodule.finrank_mono hspan_le)
  have hle'': m ≤ Module.finrank Real (affineSpan Real C).direction := by
    rw [direction_affineSpan]
    exact hle
  simpa [polyhedronDim] using hle''

/-- Construct a simplex from a finite affinely independent subset of a convex set. -/
private lemma simplex_of_affineIndependent_finite (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) {t : Set (Fin n → Real)} (htC : t ⊆ C)
    (htind : AffineIndependent Real ((↑) : t → Fin n → Real)) {m : Nat} [Fintype t]
    (hcard : Fintype.card t = m + 1) :
    ∃ P ⊆ C, IsSimplex n m P := by
  classical
  have hcard' : Fintype.card (Fin (m + 1)) = Fintype.card t := by
    simpa using hcard.symm
  let e : Fin (m + 1) ≃ t := Fintype.equivOfCardEq hcard'
  let b : Fin (m + 1) → Fin n → Real := ((↑) : t → Fin n → Real) ∘ e
  refine ⟨convexHull Real (Set.range b), ?_, ?_⟩
  · have hrange : Set.range b ⊆ C := by
      intro x hx
      rcases hx with ⟨i, rfl⟩
      exact htC (e i).property
    exact convexHull_min hrange hC
  · refine ⟨b, ?_, rfl⟩
    exact htind.comp_embedding e.toEmbedding

/-- A nonempty convex set contains a simplex of dimension `polyhedronDim`. -/
lemma exists_simplex_dim_convexSetDim (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) (hCne : C.Nonempty) :
    ∃ P ⊆ C, IsSimplex n (polyhedronDim C) P := by
  classical
  obtain ⟨t, htC, htspan, htind⟩ :=
    exists_affineIndependent (k:=Real) (V:=Fin n → Real) (s:=C)
  have htfin : t.Finite := by
    simpa using
      (finite_set_of_fin_dim_affineIndependent (k:=Real) (s:=t)
        (f:=((↑) : t → Fin n → Real)) htind)
  let ft := htfin.fintype
  have ht_nonempty : t.Nonempty := by
    apply (affineSpan_nonempty (k := ℝ) (s := t)).mp
    rw [htspan]
    exact (affineSpan_nonempty (k := ℝ) (s := C)).mpr hCne
  have hnonempty : Nonempty t := ht_nonempty.to_subtype
  have hrange : Set.range (Subtype.val : t → Fin n → ℝ) = t := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have rank_eq_card [Fintype t] [Nonempty t] :
      Fintype.card t = Module.finrank ℝ (vectorSpan ℝ t) + 1 := by
    have hcard_range : Fintype.card t =
        Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → Fin n → ℝ))) + 1 :=
      le_antisymm htind.card_le_finrank_succ
        (finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : t → Fin n → ℝ))
    rw [hrange] at hcard_range
    exact hcard_range
  have hcard : @Fintype.card t ft = polyhedronDim C + 1 := by
    rw [polyhedronDim, ← htspan, direction_affineSpan]
    exact @rank_eq_card ft hnonempty
  exact @simplex_of_affineIndependent_finite n C hC t htC htind (polyhedronDim C) ft hcard

/-- The dimension of a convex set `C` is the maximum of the dimensions of the
simplices contained in `C`. -/
theorem convexSetDim_isGreatest_simplex_dim (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) (hCne : C.Nonempty) :
    IsGreatest {m : Nat | ∃ P : Set (Fin n → Real), P ⊆ C ∧ IsSimplex n m P}
      (polyhedronDim C) := by
  refine ⟨?_, ?_⟩
  · rcases exists_simplex_dim_convexSetDim n C hC hCne with ⟨P, hPC, hsimplex⟩
    exact ⟨P, hPC, hsimplex⟩
  · intro m hm
    rcases hm with ⟨P, hPC, hsimplex⟩
    exact simplex_dim_le_convexSetDim n C m P hPC hsimplex

/-- If `D` contains a `2`-simplex, then the dimension of `D` is at least `2`. -/
private lemma two_le_polyhedronDim_of_exists_simplex_two {n : Nat} {D : Set (Fin n → Real)}
    (hsimplex : ∃ P, P ⊆ D ∧ IsSimplex n 2 P) :
    2 ≤ polyhedronDim D := by
  rcases hsimplex with ⟨P, hPD, hP⟩
  simpa using (simplex_dim_le_convexSetDim n D 2 P hPD hP)

/-- A convex set contained in an affine subspace of dimension two and containing a
`2`-simplex has affine dimension two. -/
theorem polyhedronDim_eq_two_of_subset_affineSubspace_of_exists_simplex_two (n : Nat) (D : Set (Fin n → Real))
    (hconv : Convex Real D)
    (hsub :
      ∃ A : AffineSubspace Real (Fin n → Real),
        D ⊆ (A : Set (Fin n → Real)) ∧ Module.finrank Real A.direction = 2)
    (hsimplex : ∃ P, P ⊆ D ∧ IsSimplex n 2 P) :
    polyhedronDim D = 2 := by
  have _hconv : Convex Real D := hconv
  rcases hsub with ⟨A, hDA, hArank⟩
  have hle : polyhedronDim D ≤ 2 := by
    simpa [hArank] using
      (polyhedronDim_le_finrank_direction_of_subset_affineSubspace hDA)
  have hge : 2 ≤ polyhedronDim D :=
    two_le_polyhedronDim_of_exists_simplex_two (n := n) (D := D) hsimplex
  exact Nat.le_antisymm hle hge
