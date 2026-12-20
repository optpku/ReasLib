/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import Mathlib.Data.Set.Card
import ReasLib.Optimization.IntegerProgramming.SplitDisjunction
import ReasLib.Analysis.Convex.MatrixPolyhedron.FaceCount
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetTrace
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A facet bound for the hull of two split branches

In ambient dimension at least three, the number of facets of a split hull is
bounded using the exposed face counts of its two branches in dimensions one
through two below the ambient dimension. Each hull facet is the convex hull
of its two branch traces. Counting the possible pairs of traces gives a bound
that is the product of two branch bounds.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

namespace SplitFacetBound

open scoped BigOperators Matrix

variable {n p : ℕ}

/-- The first `n` coordinates of `ℝ^(n+p)`, designated as integer coordinates. -/
@[expose] def integerIndices (n p : ℕ) : Finset (Fin (n + p)) :=
  Finset.univ.image (fun j : Fin n ↦ j.castAdd p)

/-- `Pi1` and `Pi2` are the lower and upper branches of one nonzero integral split on
`P` supported on the first `n` coordinates. -/
@[expose] def IsSplitPair
    (P Pi1 Pi2 : Set (Fin (n + p) → ℝ)) : Prop :=
  ∃ s : Split (integerIndices n p),
    Pi1 = split_branch_lower P s.π s.π0 ∧
      Pi2 = split_branch_upper P s.π s.π0

/-- `nFaces k` is the number of exposed faces of `Pi` of affine dimension `k`, for
`1 ≤ k ≤ n + p - 2`. -/
@[expose] def HasFaceCounts
    (Pi : Set (Fin (n + p) → ℝ))
    (nFaces : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n + p - 2 →
    {F : Set (Fin (n + p) → ℝ) |
        IsExposed ℝ Pi F ∧
          polyhedronDim F = k}.encard =
      (nFaces k : ℕ∞)

/-- `nFacets` records the number of facets of `Π`. -/
@[expose] def HasFacetCount
    (Pi : Set (Fin (n + p) → ℝ))
    (nFacets : ℕ) : Prop :=
  {F : Set (Fin (n + p) → ℝ) | IsFacetOf Pi F}.encard =
    (nFacets : ℕ∞)

/-- The budget for the exposed faces of one split branch counts one empty face,
a zero-dimensional allowance, the prescribed middle-dimensional counts, and a top-dimensional
allowance. -/
@[expose] def branchBudget
    (n p : ℕ)
    (nFaces : ℕ → ℕ) : ℕ :=
  1 + (2 * nFaces 1 + 2) +
    Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces +
    (2 * nFaces (n + p - 2) + 3)

/-- When `3 ≤ n + p`, `B` bounds the number of facets of the hull of a polyhedron’s split
branches using only the two functions that count their exposed faces in the middle dimensions. -/
@[expose] def IsCombinatorialFacetBound
    (n p : ℕ)
    (B : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (P Pi1 Pi2 : Set (Fin (n + p) → ℝ))
    (nFaces1 nFaces2 : ℕ → ℕ),
      is_polyhedron P →
      IsSplitPair P Pi1 Pi2 →
      3 ≤ n + p →
      HasFaceCounts Pi1 nFaces1 →
      HasFaceCounts Pi2 nFaces2 →
      {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F}.encard ≤
        (B nFaces1 nFaces2 : ℕ∞)

/-- The convex hull of the two branches of a supported split on `P` is its split hull. -/
lemma exists_splitHull_eq
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2) :
    ∃ s : Split (integerIndices n p),
      convexHull ℝ (Pi1 ∪ Pi2) = split_hull P s.π s.π0 := by
  rcases hsplit with ⟨s, rfl, rfl⟩
  -- Both branches use the same split coefficients and threshold.
  refine ⟨s, ?_⟩
  simp [split_hull]

/-- The convex hull of the two branches of a supported split on a polyhedron is polyhedral. -/
lemma isPolyhedron_convexHull
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    (hP : is_polyhedron P)
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2) :
    is_polyhedron (convexHull ℝ (Pi1 ∪ Pi2)) := by
  obtain ⟨s, hHull⟩ := exists_splitHull_eq hsplit
  obtain ⟨m, A, b, rfl⟩ := is_polyhedron_iff.mp hP
  rw [hHull]
  exact split_hull_is_polyhedron A b s.π s.π0

/-- A split-pair hull has only finitely many facets. -/
lemma finiteFacets
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    (hP : is_polyhedron P)
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2) :
    Set.Finite {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} := by
  have hHull_polyhedron :
      is_polyhedron (convexHull ℝ (Pi1 ∪ Pi2)) :=
    isPolyhedron_convexHull (n := n) (p := p) hP hsplit
  -- Facets form a subfamily of the finite exposed-face family of the hull polyhedron.
  refine (polyhedron_finite_faces (P := convexHull ℝ (Pi1 ∪ Pi2)) hHull_polyhedron).subset ?_
  intro F hF
  exact (isFacetOf_iff.mp hF).2.1

/-- Each counted family of exposed branch faces is finite because the
face-count hypothesis identifies its cardinality with a natural number. -/
private lemma countedFaceFamily_finite
    {Pi : Set (Fin (n + p) → ℝ)}
    {nFaces : ℕ → ℕ}
    (hFaces : HasFaceCounts (n := n) (p := p) Pi nFaces)
    {k : ℕ}
    (hk1 : 1 ≤ k)
    (hk2 : k ≤ n + p - 2) :
    Set.Finite {F : Set (Fin (n + p) → ℝ) |
      IsExposed ℝ Pi F ∧ polyhedronDim F = k} := by
  -- The prescribed face-count equality already realizes this family as a finite cardinal.
  exact Set.finite_of_encard_eq_coe (hFaces k hk1 hk2)

/-- Summing the prescribed dimension-by-dimension counts bounds the
whole middle-dimensional exposed-face family. -/
lemma middleFaces_encard_le_sum
    {Pi : Set (Fin (n + p) → ℝ)}
    {nFaces : ℕ → ℕ}
    (hFaces : HasFaceCounts (n := n) (p := p) Pi nFaces) :
    {F : Set (Fin (n + p) → ℝ) |
        IsExposed ℝ Pi F ∧
          1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2}.encard ≤
      (Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces : ℕ) := by
  let exactFaces : ℕ → Set (Set (Fin (n + p) → ℝ)) := fun k ↦
    {F | IsExposed ℝ Pi F ∧ polyhedronDim F = k}
  have hsubset :
      {F : Set (Fin (n + p) → ℝ) |
          IsExposed ℝ Pi F ∧
            1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2} ⊆
        ⋃ k ∈ Finset.Icc 1 (n + p - 2), exactFaces k := by
    intro F hF
    simp only [Finset.mem_Icc, Set.mem_iUnion]
    exact ⟨polyhedronDim F, ⟨hF.2.1, hF.2.2⟩, hF.1, rfl⟩
  calc
    {F : Set (Fin (n + p) → ℝ) |
        IsExposed ℝ Pi F ∧
          1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2}.encard ≤
        (⋃ k ∈ Finset.Icc 1 (n + p - 2), exactFaces k).encard :=
      Set.encard_mono hsubset
    _ ≤ ∑ k ∈ Finset.Icc 1 (n + p - 2), (exactFaces k).encard :=
      Finset.set_encard_biUnion_le _ _
    _ = (Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces : ℕ) := by
      calc
        ∑ k ∈ Finset.Icc 1 (n + p - 2), (exactFaces k).encard =
            ∑ k ∈ Finset.Icc 1 (n + p - 2), (nFaces k : ℕ∞) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hkBounds : 1 ≤ k ∧ k ≤ n + p - 2 := Finset.mem_Icc.mp hk
              simpa [exactFaces] using hFaces k hkBounds.1 hkBounds.2
        _ = (Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces : ℕ) := by
              norm_cast

/-- The zero-dimensional exposed-face bucket, including the conventional
empty face whose affine-span direction also has rank zero. -/
private def branchZeroFaces (Pi : Set (Fin (n + p) → ℝ)) :
    Set (Set (Fin (n + p) → ℝ)) :=
  {F | IsExposed ℝ Pi F ∧ polyhedronDim F = 0}

/-- The exposed faces in the prescribed middle dimensions. -/
private def branchMiddleFaces (Pi : Set (Fin (n + p) → ℝ)) :
    Set (Set (Fin (n + p) → ℝ)) :=
  {F | IsExposed ℝ Pi F ∧
    1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2}

/-- The residual exposed faces in the two possible ambient top ranks. -/
private def branchTopFaces (Pi : Set (Fin (n + p) → ℝ)) :
    Set (Set (Fin (n + p) → ℝ)) :=
  {F | IsExposed ℝ Pi F ∧ n + p - 1 ≤ polyhedronDim F}

/-- The empty face and the exposed faces in the zero, middle, and top dimension ranges. -/
private def branchAuditedFaces (Pi : Set (Fin (n + p) → ℝ)) :
    Set (Set (Fin (n + p) → ℝ)) :=
  {F | IsExposed ℝ Pi F ∧
    (F = ∅ ∨ polyhedronDim F = 0 ∨
      (1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2) ∨
      n + p - 1 ≤ polyhedronDim F)}

/-- Once the two boundary buckets are controlled, the prescribed middle
counts give the complete branch budget. -/
private lemma branchAuditedFaces_encard_le_branchBudget
    {Pi : Set (Fin (n + p) → ℝ)}
    {nFaces : ℕ → ℕ}
    (hFaces : HasFaceCounts (n := n) (p := p) Pi nFaces)
    (hzero : (branchZeroFaces (n := n) (p := p) Pi).encard ≤
      ((2 * nFaces 1 + 2 : ℕ) : ℕ∞))
    (htop : (branchTopFaces (n := n) (p := p) Pi).encard ≤
      ((2 * nFaces (n + p - 2) + 3 : ℕ) : ℕ∞)) :
    (branchAuditedFaces (n := n) (p := p) Pi).encard ≤
      (branchBudget n p nFaces : ℕ∞) := by
  let emptyFamily : Set (Set (Fin (n + p) → ℝ)) := {∅}
  have hsubset :
      branchAuditedFaces (n := n) (p := p) Pi ⊆
        ((emptyFamily ∪ branchZeroFaces (n := n) (p := p) Pi) ∪
          branchMiddleFaces (n := n) (p := p) Pi) ∪
            branchTopFaces (n := n) (p := p) Pi := by
    intro F hF
    rcases hF.2 with hEmpty | hZero | hMiddle | hTop
    · exact Or.inl (Or.inl (Or.inl (by simp [emptyFamily, hEmpty])))
    · exact Or.inl (Or.inl (Or.inr ⟨hF.1, hZero⟩))
    · exact Or.inl (Or.inr ⟨hF.1, hMiddle⟩)
    · exact Or.inr ⟨hF.1, hTop⟩
  have hmiddle :
      (branchMiddleFaces (n := n) (p := p) Pi).encard ≤
        (Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces : ℕ) := by
    simpa [branchMiddleFaces] using
      middleFaces_encard_le_sum (n := n) (p := p) hFaces
  calc
    (branchAuditedFaces (n := n) (p := p) Pi).encard ≤
        (((emptyFamily ∪ branchZeroFaces (n := n) (p := p) Pi) ∪
          branchMiddleFaces (n := n) (p := p) Pi) ∪
            branchTopFaces (n := n) (p := p) Pi).encard := Set.encard_mono hsubset
    _ ≤ ((emptyFamily ∪ branchZeroFaces (n := n) (p := p) Pi) ∪
          branchMiddleFaces (n := n) (p := p) Pi).encard +
        (branchTopFaces (n := n) (p := p) Pi).encard := Set.encard_union_le _ _
    _ ≤ (emptyFamily ∪ branchZeroFaces (n := n) (p := p) Pi).encard +
          (branchMiddleFaces (n := n) (p := p) Pi).encard +
        (branchTopFaces (n := n) (p := p) Pi).encard := by
          gcongr
          exact Set.encard_union_le _ _
    _ ≤ (emptyFamily.encard + (branchZeroFaces (n := n) (p := p) Pi).encard) +
          (branchMiddleFaces (n := n) (p := p) Pi).encard +
        (branchTopFaces (n := n) (p := p) Pi).encard := by
          gcongr
          exact Set.encard_union_le _ _
    _ ≤ (1 : ℕ∞) + (2 * nFaces 1 + 2 : ℕ) +
          (Finset.sum (Finset.Icc 1 (n + p - 2)) nFaces : ℕ) +
        (2 * nFaces (n + p - 2) + 3 : ℕ) := by
          simp only [emptyFamily, Set.encard_singleton]
          gcongr
    _ = (branchBudget n p nFaces : ℕ∞) := by
          simp [branchBudget]

/-- Adjoining the lower split inequality to a polyhedral presentation
again gives a polyhedron. -/
private lemma splitBranchLower_isPolyhedron
    {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) (π : Fin d → ℤ) (π0 : ℤ) :
    is_polyhedron (split_branch_lower Q π π0) := by
  obtain ⟨m, A, b, rfl⟩ := is_polyhedron_iff.mp hQ
  exact is_polyhedron_iff.mpr ⟨m + 1, _, _, split_branch_lower_eq_primal_feasible_region A b π π0⟩

/-- Adjoining the negated upper split inequality to a polyhedral
presentation again gives a polyhedron. -/
private lemma splitBranchUpper_isPolyhedron
    {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) (π : Fin d → ℤ) (π0 : ℤ) :
    is_polyhedron (split_branch_upper Q π π0) := by
  obtain ⟨m, A, b, rfl⟩ := is_polyhedron_iff.mp hQ
  exact is_polyhedron_iff.mpr ⟨m + 1, _, _, split_branch_upper_eq_primal_feasible_region A b π π0⟩

/-- The two split branches satisfy the endpoint incidence estimates that reduce zero-dimensional
faces to edges and ambient-top faces to codimension-two faces. -/
private lemma splitPair_boundaryFaceCounts_le
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    {nFaces1 nFaces2 : ℕ → ℕ}
    (hP : is_polyhedron P)
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2)
    (hambient : 3 ≤ n + p)
    (hFaces1 : HasFaceCounts (n := n) (p := p) Pi1 nFaces1)
    (hFaces2 : HasFaceCounts (n := n) (p := p) Pi2 nFaces2) :
    ((branchZeroFaces (n := n) (p := p) Pi1).encard ≤
        ((2 * nFaces1 1 + 2 : ℕ) : ℕ∞) ∧
      (branchTopFaces (n := n) (p := p) Pi1).encard ≤
        ((2 * nFaces1 (n + p - 2) + 3 : ℕ) : ℕ∞)) ∧
    ((branchZeroFaces (n := n) (p := p) Pi2).encard ≤
        ((2 * nFaces2 1 + 2 : ℕ) : ℕ∞) ∧
      (branchTopFaces (n := n) (p := p) Pi2).encard ≤
        ((2 * nFaces2 (n + p - 2) + 3 : ℕ) : ℕ∞)) := by
  rcases hsplit with ⟨s, rfl, rfl⟩
  have hLower :
      is_polyhedron (split_branch_lower P s.π s.π0) :=
    splitBranchLower_isPolyhedron hP s.π s.π0
  have hUpper :
      is_polyhedron (split_branch_upper P s.π s.π0) :=
    splitBranchUpper_isPolyhedron hP s.π s.π0
  have hIndexOne : 1 ≤ n + p - 2 := by omega
  have hLowerOne := hFaces1 1 (by omega) hIndexOne
  have hLowerCodimTwo := hFaces1 (n + p - 2) hIndexOne (by omega)
  have hUpperOne := hFaces2 1 (by omega) hIndexOne
  have hUpperCodimTwo := hFaces2 (n + p - 2) hIndexOne (by omega)
  -- Apply the endpoint and ridge bounds to each branch, then substitute the prescribed counts.
  constructor
  · constructor
    · simpa [branchZeroFaces, hLowerOne] using
        MatrixPolyhedron.zeroDimensionalExposedFaces_encard_le hLower
    · simpa [branchTopFaces, hLowerCodimTwo] using
        MatrixPolyhedron.ambientTopExposedFaces_encard_le hLower hambient
  · constructor
    · simpa [branchZeroFaces, hUpperOne] using
        MatrixPolyhedron.zeroDimensionalExposedFaces_encard_le hUpper
    · simpa [branchTopFaces, hUpperCodimTwo] using
        MatrixPolyhedron.ambientTopExposedFaces_encard_le hUpper hambient

/-- The convex hull of the two branches of a polyhedron’s split has a finite natural facet count. -/
lemma exists_facetCount
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    (hP : is_polyhedron P)
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2) :
    ∃ nFacets : ℕ,
      HasFacetCount (convexHull ℝ (Pi1 ∪ Pi2)) nFacets := by
  have hfiniteFacets :
      Set.Finite {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} :=
    finiteFacets (n := n) (p := p) hP hsplit
  -- Convert the finite facet family into the natural facet count.
  refine ⟨hfiniteFacets.toFinset.card, ?_⟩
  exact hfiniteFacets.encard_eq_coe_toFinset_card

/-- Every branch trace lies in one of the counting buckets needed for the
final combinatorial estimate. -/
private lemma polyhedronDim_countingBucket
    (F : Set (Fin (n + p) → ℝ)) :
    F = ∅ ∨
      polyhedronDim F = 0 ∨
      (1 ≤ polyhedronDim F ∧ polyhedronDim F ≤ n + p - 2) ∨
      n + p - 1 ≤ polyhedronDim F := by
  -- First separate the empty and zero-dimensional cases, then bucket the positive dimension by
  -- whether it lies inside or above the prescribed range.
  by_cases hEmpty : F = ∅
  · exact Or.inl hEmpty
  · right
    by_cases hZero : polyhedronDim F = 0
    · exact Or.inl hZero
    · have hPos : 1 ≤ polyhedronDim F := by
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hZero)
      by_cases hRange : polyhedronDim F ≤ n + p - 2
      · exact Or.inr (Or.inl ⟨hPos, hRange⟩)
      · exact Or.inr (Or.inr (by omega))

/-- Each facet trace is empty, has dimension zero, has dimension between 1 and
n + p - 2, or has dimension at least n + p - 1. -/
private lemma facetTraceDimensionAudit
    {Pi1 Pi2 F : Set (Fin (n + p) → ℝ)}
    (_hFacet : IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F) :
    (Pi1 ∩ F = ∅ ∨
        polyhedronDim (Pi1 ∩ F) = 0 ∨
        (1 ≤ polyhedronDim (Pi1 ∩ F) ∧ polyhedronDim (Pi1 ∩ F) ≤ n + p - 2) ∨
        n + p - 1 ≤ polyhedronDim (Pi1 ∩ F)) ∧
      (Pi2 ∩ F = ∅ ∨
        polyhedronDim (Pi2 ∩ F) = 0 ∨
        (1 ≤ polyhedronDim (Pi2 ∩ F) ∧ polyhedronDim (Pi2 ∩ F) ≤ n + p - 2) ∨
        n + p - 1 ≤ polyhedronDim (Pi2 ∩ F)) := by
  -- Once the trace pair has been fixed, the audit is a pure `polyhedronDim` bucket split on each
  -- branch component separately.
  exact ⟨polyhedronDim_countingBucket (n := n) (p := p) (Pi1 ∩ F),
    polyhedronDim_countingBucket (n := n) (p := p) (Pi2 ∩ F)⟩

/-- Both coordinates in the image of the facet trace map satisfy the four dimension cases. -/
private lemma facetTracePairImage_subset_auditedPairs
    {Pi1 Pi2 : Set (Fin (n + p) → ℝ)} :
    MatrixPolyhedron.facetTracePair Pi1 Pi2 ''
        {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} ⊆
      {T : Set (Fin (n + p) → ℝ) × Set (Fin (n + p) → ℝ) |
        (T.1 = ∅ ∨
            polyhedronDim T.1 = 0 ∨
            (1 ≤ polyhedronDim T.1 ∧ polyhedronDim T.1 ≤ n + p - 2) ∨
            n + p - 1 ≤ polyhedronDim T.1) ∧
          (T.2 = ∅ ∨
            polyhedronDim T.2 = 0 ∨
            (1 ≤ polyhedronDim T.2 ∧ polyhedronDim T.2 ≤ n + p - 2) ∨
            n + p - 1 ≤ polyhedronDim T.2)} := by
  rintro T ⟨F, hF, rfl⟩
  -- The audited trace buckets are exactly the two componentwise `polyhedronDim` splits above.
  simpa [MatrixPolyhedron.facetTracePair] using
    facetTraceDimensionAudit (n := n) (p := p) (Pi1 := Pi1) (Pi2 := Pi2) (F := F) hF

/-- The facet-trace image is finite because the hull facet family is
finite for every split pair of a polyhedron. -/
private lemma facetTracePairImage_finite
    {P Pi1 Pi2 : Set (Fin (n + p) → ℝ)}
    (hP : is_polyhedron P)
    (hsplit : IsSplitPair (n := n) (p := p) P Pi1 Pi2) :
    Set.Finite
      (MatrixPolyhedron.facetTracePair Pi1 Pi2 ''
        {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F}) := by
  have hfiniteFacets :
      Set.Finite {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} :=
    finiteFacets (n := n) (p := p) hP hsplit
  -- The trace set is just the direct image of the finite hull-facet family.
  exact hfiniteFacets.image (MatrixPolyhedron.facetTracePair Pi1 Pi2)

/-- A family of pairs bounded componentwise by two face families has
cardinality at most the product of their cardinality budgets. -/
private lemma encard_le_productBudget_of_subset
    {α β : Type*}
    {U : Set (α × β)}
    {S : Set α}
    {T : Set β}
    {a b : ℕ}
    (hU : U ⊆ S ×ˢ T)
    (hS : S.encard ≤ (a : ℕ∞))
    (hT : T.encard ≤ (b : ℕ∞)) :
    U.encard ≤ ((a * b : ℕ) : ℕ∞) := by
  -- First enlarge to the componentwise product, then multiply the two supplied bounds.
  calc
    U.encard ≤ (S ×ˢ T).encard := Set.encard_mono hU
    _ = S.encard * T.encard := Set.encard_prod
    _ ≤ (a : ℕ∞) * (b : ℕ∞) := mul_le_mul hS hT (by simp) (by simp)
    _ = ((a * b : ℕ) : ℕ∞) := by rw [ENat.natCast_mul]

/-- In ambient dimension `n + p ≥ 3`, there is a uniform upper bound for the number of
facets of the convex hull of two split branches of a polyhedron. It depends only on the exposed
face counts of the two branches in dimensions `1` through `n + p - 2`. -/
theorem exists_combinatorialFacetBound
    (hambient : 3 ≤ n + p) :
    ∃ B : (ℕ → ℕ) → (ℕ → ℕ) → ℕ,
      IsCombinatorialFacetBound n p B := by
  classical
  -- Each hull facet determines two exposed traces cut out by one supporting equality.
  refine ⟨fun nFaces1 nFaces2 ↦
    branchBudget n p nFaces1 * branchBudget n p nFaces2, ?_⟩
  intro P Pi1 Pi2 nFaces1 nFaces2 hP hsplit _hambient hFaces1 hFaces2
  let traceImage :
      Set (Set (Fin (n + p) → ℝ) × Set (Fin (n + p) → ℝ)) :=
    MatrixPolyhedron.facetTracePair Pi1 Pi2 ''
      {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F}
  have htraceImage_finite : traceImage.Finite := by
    -- Finiteness of the facet family gives finiteness of its trace image.
    simpa [traceImage] using
      facetTracePairImage_finite (n := n) (p := p) (P := P) (Pi1 := Pi1) (Pi2 := Pi2) hP hsplit
  have hfacetEncard_eq_traceImage :
      {F : Set (Fin (n + p) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F}.encard =
        traceImage.encard := by
    -- The facet is reconstructed from its two branch traces, so counting facets reduces
    -- injectively to counting trace pairs.
    simpa [traceImage] using
      (MatrixPolyhedron.facetTracePair_injOn (Pi1 := Pi1) (Pi2 := Pi2)).encard_image.symm
  have htraceImage_exposed :
      traceImage ⊆
        {T : Set (Fin (n + p) → ℝ) × Set (Fin (n + p) → ℝ) |
          IsExposed ℝ Pi1 T.1 ∧ IsExposed ℝ Pi2 T.2} := by
    -- The geometric decomposition records exposedness for both components of every trace pair.
    simpa [traceImage] using
      MatrixPolyhedron.facetTracePair_image_subset_exposedPairs (Pi1 := Pi1) (Pi2 := Pi2)
  have htraceImage_audit :
      traceImage ⊆
        {T : Set (Fin (n + p) → ℝ) × Set (Fin (n + p) → ℝ) |
          (T.1 = ∅ ∨
              polyhedronDim T.1 = 0 ∨
              (1 ≤ polyhedronDim T.1 ∧ polyhedronDim T.1 ≤ n + p - 2) ∨
              n + p - 1 ≤ polyhedronDim T.1) ∧
            (T.2 = ∅ ∨
              polyhedronDim T.2 = 0 ∨
              (1 ≤ polyhedronDim T.2 ∧ polyhedronDim T.2 ≤ n + p - 2) ∨
              n + p - 1 ≤ polyhedronDim T.2)} := by
    -- The dimension partition includes the two ambient top ranks.
    simpa [traceImage] using
      facetTracePairImage_subset_auditedPairs (n := n) (p := p) (Pi1 := Pi1) (Pi2 := Pi2)
  have htraceImage_subset :
      traceImage ⊆
        branchAuditedFaces (n := n) (p := p) Pi1 ×ˢ
          branchAuditedFaces (n := n) (p := p) Pi2 := by
    intro T hT
    have hExposed := htraceImage_exposed hT
    have hAudit := htraceImage_audit hT
    exact ⟨⟨hExposed.1, hAudit.1⟩, hExposed.2, hAudit.2⟩
  obtain ⟨⟨hzero1, htop1⟩, ⟨hzero2, htop2⟩⟩ :=
    splitPair_boundaryFaceCounts_le (n := n) (p := p) hP hsplit hambient hFaces1 hFaces2
  have hbranch1 :
      (branchAuditedFaces (n := n) (p := p) Pi1).encard ≤
        (branchBudget n p nFaces1 : ℕ∞) :=
    branchAuditedFaces_encard_le_branchBudget hFaces1 hzero1 htop1
  have hbranch2 :
      (branchAuditedFaces (n := n) (p := p) Pi2).encard ≤
        (branchBudget n p nFaces2 : ℕ∞) :=
    branchAuditedFaces_encard_le_branchBudget hFaces2 hzero2 htop2
  -- The two branch budgets multiply after the trace image is placed in their Cartesian product.
  rw [hfacetEncard_eq_traceImage]
  exact encard_le_productBudget_of_subset htraceImage_subset hbranch1 hbranch2

end SplitFacetBound
