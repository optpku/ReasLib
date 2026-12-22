/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.SubsetRank
public import ReasLib.Optimization.MixedInteger.Flattening
public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl

/-!
# Linear Lovász–Schrijver rounds on mixed polytopes

For a polytope in `[0,1]^n × ℝ^n`, flatten the two blocks before
applying the linear Lovász–Schrijver operator. After `t` rounds,
transporting the result back to the product space puts it inside the
convex hull of feasible points that are binary on any chosen subset
of at most `t` first-block coordinates. The proof applies the
prefix-coordinate result through the flattening equivalence.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.6.
-/

public section

open Function

namespace LovaszSchrijver

variable {n p : ℕ}

/-- The points of `P ⊆ ℝ^n × ℝ^p` whose first-block coordinates indexed by `I` are binary. -/
@[expose] def mixedBinaryPointsOn
    (P : Set (MixedRealPoint n p))
    (I : Finset (Fin n)) : Set (MixedRealPoint n p) :=
  {x | x ∈ P ∧ ∀ i ∈ I, x.1 i = 0 ∨ x.1 i = 1}

/-- Membership in `mixedBinaryPointsOn P I` means belonging to `P` and having
binary first-block coordinates on the index set `I`. -/
theorem mem_mixedBinaryPointsOn_iff
    (P : Set (MixedRealPoint n p))
    (I : Finset (Fin n))
    (x : MixedRealPoint n p) :
    x ∈ mixedBinaryPointsOn P I ↔
      x ∈ P ∧ ∀ i ∈ I, x.1 i = 0 ∨ x.1 i = 1 :=
  Iff.rfl

/-- A point belongs to the mixed binary filter if it belongs to `P` and its first block
belongs to the binary-prefix filter of the projection `Prod.fst '' P` on `I`. -/
theorem mem_mixedBinaryPointsOn_iff_fst
    (P : Set (MixedRealPoint n p))
    (I : Finset (Fin n))
    (x : MixedRealPoint n p) :
    x ∈ mixedBinaryPointsOn P I ↔
      x ∈ P ∧
        x.1 ∈ binary_prefix_points_on_subset (Nat.le_refl n) (Prod.fst '' P) I := by
  constructor
  · rintro ⟨hxP, hxI⟩
    refine ⟨hxP, ?_⟩
    refine ⟨⟨x, hxP, rfl⟩, ?_⟩
    simpa using hxI
  · rintro ⟨hxP, hxI⟩
    refine ⟨hxP, ?_⟩
    simpa using hxI.2

/-- Flattening sends the mixed points of `P` that are binary on `I` to the points
of the flattened set that are binary on the same prefix coordinates. -/
theorem appendEquiv_image_mixedBinaryPointsOn
    (P : Set (MixedRealPoint n p))
    (I : Finset (Fin n)) :
    Fin.appendEquiv n p '' mixedBinaryPointsOn P I =
      binary_prefix_points_on_subset (Nat.le_add_right n p) (Fin.appendEquiv n p '' P) I := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro i hi
    simpa [Fin.appendEquiv] using hx.2 i hi
  · rintro ⟨⟨x, hxP, rfl⟩, hxI⟩
    refine ⟨x, ⟨hxP, ?_⟩, rfl⟩
    intro i hi
    simpa [Fin.appendEquiv] using hxI i hi

/-- For a polytope `P` in `[0,1]^n × ℝ^n`, the `t`th linear Lovász–Schrijver
iterate of the flattened polytope, transported back to the product space, lies
in the convex hull of the points of `P` with binary first-block coordinates on
any selection `I` with `I.card ≤ t`. -/
theorem iterate_subset_convexHull_mixedBinaryPointsOn
    (P : Set (MixedRealPoint n n))
    (hP_polytope : P.IsPolytope ℝ)
    (hP_subset :
      P ⊆ (Set.Icc (0 : Fin n → ℝ) 1) ×ˢ (Set.univ : Set (Fin n → ℝ)))
    (t : ℕ)
    (I : Finset (Fin n))
    (hI : I.card ≤ t) :
    (Fin.appendEquiv n n).symm '' ((lovasz_schrijver_N^[t]) ((Fin.appendEquiv n n) '' P)) ⊆
      convexHull ℝ (mixedBinaryPointsOn P I) := by
  let e : MixedRealPoint n n ≃ₗ[ℝ] (Fin (n + n) → ℝ) :=
    (Fin.appendEquiv (α := ℝ) n n).toLinearEquiv Fin.isLinearMap_appendEquiv
  let Q : Set (Fin (n + n) → ℝ) := Fin.appendEquiv n n '' P
  let hp : n ≤ n + n := Nat.le_add_right n n
  have hQ_polytope : Q.IsPolytope ℝ := by
    rcases hP_polytope with ⟨V, hV_finite, hP_eq⟩
    refine ⟨e '' V, hV_finite.image e, ?_⟩
    -- A linear map commutes with convex hull, so the finite vertex presentation flattens.
    simp only [Q, e]
    rw [hP_eq]
    exact appendEquiv_image_convexHull V
  have hQ_polyhedron : is_polyhedron Q :=
    (polytope_iff_bounded_polyhedron Q).mp hQ_polytope |>.1
  have hQ_subset : Q ⊆ prefix_unit_box hp := by
    rintro z ⟨x, hxP, rfl⟩
    rw [mem_prefix_unit_box_iff]
    intro i
    have hxFirst : x.1 ∈ Set.Icc (0 : Fin n → ℝ) 1 := (hP_subset hxP).1
    have hxi : 0 ≤ x.1 i ∧ x.1 i ≤ 1 :=
      ⟨hxFirst.1 i, hxFirst.2 i⟩
    simpa [hp, Fin.appendEquiv] using hxi
  have hflat :
      (lovasz_schrijver_N^[t]) Q ⊆
        convexHull ℝ (binary_prefix_points_on_subset hp Q I) :=
    iterate_subset_convexHull_binary_prefix_points_on_subset hp Q hQ_polyhedron hQ_subset t I hI
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzHull :
      z ∈ convexHull ℝ (e '' mixedBinaryPointsOn P I) := by
    have hzFlat := hflat hz
    have hbinaryImage :
        e '' mixedBinaryPointsOn P I =
          binary_prefix_points_on_subset hp Q I := by
      exact appendEquiv_image_mixedBinaryPointsOn P I
    rwa [hbinaryImage]
  -- Finally apply the inverse linear equivalence to the flattened convex-hull membership.
  have hImageHull :
      e.symm '' convexHull ℝ (e '' mixedBinaryPointsOn P I) =
        convexHull ℝ (mixedBinaryPointsOn P I) := by
    have hinverseImage :
        e.symm '' (e '' mixedBinaryPointsOn P I) =
          mixedBinaryPointsOn P I := by
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, hxz⟩, hzy⟩
        subst z
        have hxy : x = y := by
          simpa using hzy
        exact hxy ▸ hx
      · intro hy
        refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
        exact e.symm_apply_apply y
    calc
      e.symm '' convexHull ℝ (e '' mixedBinaryPointsOn P I) =
          convexHull ℝ (e.symm '' (e '' mixedBinaryPointsOn P I)) :=
        e.symm.toLinearMap.image_convexHull _
      _ = convexHull ℝ (mixedBinaryPointsOn P I) := by
        rw [hinverseImage]
  rw [← hImageHull]
  exact ⟨z, hzHull, rfl⟩

end LovaszSchrijver
