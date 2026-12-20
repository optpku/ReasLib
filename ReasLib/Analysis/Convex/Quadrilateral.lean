/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.LinearAlgebra.TriangleDeterminant
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.Between
import ReasLib.Analysis.Convex.FiniteCombination
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convex quadrilaterals and their edges

A convex quadrilateral is the convex hull of four distinct planar
points, each outside the convex hull of the other three. Such a hull
is a full-dimensional compact polyhedron, and no three of its
vertices are collinear.

A Radon partition supplies intersecting diagonals and lets the
vertices be numbered so that the four successive segments are
distinct facets. The module also defines the unit-area parallelogram
condition using opposite midpoints and a determinant.
-/

public section

open scoped Pointwise Matrix

/-- The three vertices of a `Fin 4`-indexed quadrilateral vertex family other than the `i`th one. -/
@[expose] def Quadrilateral.otherVertices
    (v : Fin 4 → (Fin 2 → ℝ))
    (i : Fin 4) : Set (Fin 2 → ℝ) :=
  Set.range fun j : {j : Fin 4 // j ≠ i} ↦ v j

/-- `Quadrilateral.HasVertices Q v` means that the planar set `Q` is the convex hull of the four
listed vertices `v`. -/
@[expose] def Quadrilateral.HasVertices (Q : Set (Fin 2 → ℝ)) (v : Fin 4 → (Fin 2 → ℝ)) : Prop :=
  Q = convexHull ℝ (Set.range v)

/-- A planar convex set is a quadrilateral when it is the convex hull of four distinct vertices
and each listed vertex is extreme among the other three. -/
@[expose] def IsQuadrilateral (Q : Set (Fin 2 → ℝ)) : Prop :=
  ∃ v : Fin 4 → (Fin 2 → ℝ),
    Function.Injective v ∧
      Quadrilateral.HasVertices Q v ∧
        ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)

/-- The `i`th edge of a `Fin 4`-indexed quadrilateral witness joins `v i` to the next cyclic
vertex `v (i + 1)`. -/
@[expose] def Quadrilateral.edge
    (v : Fin 4 → (Fin 2 → ℝ))
    (i : Fin 4) : Set (Fin 2 → ℝ) :=
  segment ℝ (v i) (v (i + 1))

/-- A `Fin 4`-indexed family lists the vertices of a parallelogram of area one when opposite
vertices have the same midpoint and the parallelogram area computed from one adjacent edge pair is
`1`. -/
@[expose] def Quadrilateral.IsUnitAreaParallelogram (v : Fin 4 → (Fin 2 → ℝ)) : Prop :=
  v 0 + v 2 = v 1 + v 3 ∧
    |PlanarTriangle.det (v 0) (v 1) (v 3)| = 1

/-- Any vertex other than `i` belongs to the auxiliary set of the other
three quadrilateral vertices. -/
lemma Quadrilateral.mem_otherVertices
    {v : Fin 4 → (Fin 2 → ℝ)} {i j : Fin 4}
    (hji : j ≠ i) :
    v j ∈ Quadrilateral.otherVertices v i := by
  exact ⟨⟨j, hji⟩, rfl⟩

/-- The first three vertices of a quadrilateral witness are not
collinear. -/
private lemma Quadrilateral.firstThree_not_collinear
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)) :
    ¬ Collinear ℝ ({v 0, v 1, v 2} : Set (Fin 2 → ℝ)) := by
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h012 | h120 | h201
  · -- If `v 1` lies between `v 0` and `v 2`, then `v 1` lies in the convex hull of the other
    -- three vertices, contradicting the quadrilateral witness.
    have hseg : v 1 ∈ segment ℝ (v 0) (v 2) := by
      exact (mem_segment_iff_wbtw).2 h012
    have hsubset :
        segment ℝ (v 0) (v 2) ⊆ convexHull ℝ (Quadrilateral.otherVertices v 1) :=
      segment_subset_convexHull
        (Quadrilateral.mem_otherVertices (i := 1) (j := 0) (by decide))
        (Quadrilateral.mem_otherVertices (i := 1) (j := 2) (by decide))
    exact hverts 1 (hsubset hseg)
  · -- The same midpoint-free argument applies when `v 2` lies between `v 1` and `v 0`.
    have hseg : v 2 ∈ segment ℝ (v 1) (v 0) := by
      exact (mem_segment_iff_wbtw).2 h120
    have hsubset :
        segment ℝ (v 1) (v 0) ⊆ convexHull ℝ (Quadrilateral.otherVertices v 2) :=
      segment_subset_convexHull
        (Quadrilateral.mem_otherVertices (i := 2) (j := 1) (by decide))
        (Quadrilateral.mem_otherVertices (i := 2) (j := 0) (by decide))
    exact hverts 2 (hsubset hseg)
  · -- The last collinear ordering would place `v 0` in the convex hull of the remaining
    -- vertices.
    have hseg : v 0 ∈ segment ℝ (v 2) (v 1) := by
      exact (mem_segment_iff_wbtw).2 h201
    have hsubset :
        segment ℝ (v 2) (v 1) ⊆ convexHull ℝ (Quadrilateral.otherVertices v 0) :=
      segment_subset_convexHull
        (Quadrilateral.mem_otherVertices (i := 0) (j := 2) (by decide))
        (Quadrilateral.mem_otherVertices (i := 0) (j := 1) (by decide))
    exact hverts 0 (hsubset hseg)

/-- Deleting the `i`th index from the witness family matches the image
of the complement singleton set. -/
lemma Quadrilateral.otherVertices_eq_image_compl_singleton
    (v : Fin 4 → (Fin 2 → ℝ))
    (i : Fin 4) :
    Quadrilateral.otherVertices v i = v '' ({i} : Set (Fin 4))ᶜ := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simpa using j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by simpa using hj⟩, rfl⟩

/-- The four listed quadrilateral vertices are convex independent. -/
lemma Quadrilateral.convexIndependent_of_extreme
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)) :
    ConvexIndependent ℝ v := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  have hs : v '' (s \ {i}) ⊆ Quadrilateral.otherVertices v i := by
    rw [Quadrilateral.otherVertices_eq_image_compl_singleton]
    exact Set.image_mono fun _ hj ↦ hj.2
  exact hverts i (convexHull_mono hs hi)

/-- A listed quadrilateral vertex belongs to the convex hull of a
subfamily exactly when that subfamily contains the corresponding index. -/
private lemma Quadrilateral.witness_mem_convexHull_iff
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i))
    (s : Set (Fin 4))
    (i : Fin 4) :
    v i ∈ convexHull ℝ (v '' s) ↔ i ∈ s := by
  -- The convex-independence package gives the needed hull-membership test immediately.
  exact (Quadrilateral.convexIndependent_of_extreme hverts).mem_convexHull_iff s i

/-- Reindexing a quadrilateral witness by a permutation preserves the
auxiliary set of the other three vertices. -/
private lemma Quadrilateral.otherVertices_comp_perm
    (v : Fin 4 → (Fin 2 → ℝ))
    (σ : Equiv.Perm (Fin 4))
    (i : Fin 4) :
    Quadrilateral.otherVertices (v ∘ σ) i = Quadrilateral.otherVertices v (σ i) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    -- Push the omitted-index witness forward through the permutation.
    refine ⟨⟨σ j.1, ?_⟩, rfl⟩
    intro hσ
    apply j.2
    exact σ.injective hσ
  · rintro ⟨j, rfl⟩
    -- Pull the omitted-index witness back through the inverse permutation.
    refine ⟨⟨σ.symm j.1, ?_⟩, ?_⟩
    · intro hσ
      apply j.2
      simpa using congrArg σ hσ
    · simp

/-- Reindexing the listed vertices by a permutation preserves the
quadrilateral realization of `Q`. -/
private lemma Quadrilateral.hasVertices_comp_perm
    {Q : Set (Fin 2 → ℝ)} {v : Fin 4 → (Fin 2 → ℝ)}
    (σ : Equiv.Perm (Fin 4))
    (hQv : Quadrilateral.HasVertices Q v) :
    Quadrilateral.HasVertices Q (v ∘ σ) := by
  -- The vertex range is unchanged under a permutation reindexing.
  rw [Quadrilateral.HasVertices, hQv]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ.symm i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, by simp⟩

/-- Reindexing by a permutation preserves the extreme-point witness
hypotheses of a quadrilateral. -/
private lemma Quadrilateral.extreme_comp_perm
    {v : Fin 4 → (Fin 2 → ℝ)}
    (σ : Equiv.Perm (Fin 4))
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)) :
    ∀ i : Fin 4, (v ∘ σ) i ∉ convexHull ℝ (Quadrilateral.otherVertices (v ∘ σ) i) := by
  intro i
  -- After reindexing, the omitted-vertex hull is exactly the old one at the permuted index.
  simpa [Function.comp, Quadrilateral.otherVertices_comp_perm] using hverts (σ i)

/-- The four extreme quadrilateral vertices admit a genuine `2+2`
Radon partition. -/
private lemma Quadrilateral.radonPartition_twoTwo
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)) :
    ∃ I : Set (Fin 4),
      I.ncard = 2 ∧
        (convexHull ℝ (v '' I) ∩ convexHull ℝ (v '' Iᶜ)).Nonempty := by
  classical
  -- The ambient plane has dimension `2`, so four listed vertices are automatically affinely
  -- dependent and Radon's theorem applies.
  have hNotAff : ¬ AffineIndependent ℝ v := by
    have hspan_le : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2 := by
      simpa using (Submodule.finrank_le (vectorSpan ℝ (Set.range v)))
    exact
      (finrank_vectorSpan_le_iff_not_affineIndependent (k := ℝ) (p := v) (n := 2)
        (by simp)).1 hspan_le
  rcases Convex.radon_partition hNotAff with ⟨I, hIinter⟩
  have hI_nonempty : I.Nonempty := by
    -- An empty side would force one Radon hull to be empty, contradicting the intersection
    -- witness.
    by_contra hI
    have hHullEmpty : convexHull ℝ (v '' I) = ∅ := by
      simp [Set.not_nonempty_iff_eq_empty.mp hI]
    exact hIinter.ne_empty (by rw [hHullEmpty, Set.empty_inter])
  have hIc_nonempty : Iᶜ.Nonempty := by
    -- The same empty-hull contradiction rules out an empty complementary side.
    by_contra hIc
    have hHullEmpty : convexHull ℝ (v '' Iᶜ) = ∅ := by
      simp [Set.not_nonempty_iff_eq_empty.mp hIc]
    exact hIinter.ne_empty (by rw [hHullEmpty, Set.inter_empty])
  have hI_gt_one : 1 < I.ncard := by
    -- A singleton Radon side would put one vertex in the hull of the other three, contradicting
    -- the quadrilateral witness.
    by_contra hI_le
    rw [not_lt] at hI_le
    rcases (Set.ncard_le_one_iff_eq (s := I)).1 hI_le with hIeq | ⟨i, hIeq⟩
    · exact hI_nonempty.ne_empty hIeq
    · rcases hIinter with ⟨x, hxI, hxIc⟩
      have hxi : x = v i := by
        simpa [hIeq] using hxI
      have hvi : v i ∈ convexHull ℝ (Quadrilateral.otherVertices v i) := by
        rw [← hxi]
        simpa [hIeq, Quadrilateral.otherVertices_eq_image_compl_singleton] using hxIc
      exact hverts i hvi
  have hIc_gt_one : 1 < Iᶜ.ncard := by
    -- The complementary side cannot be a singleton for the same extreme-point reason.
    by_contra hIc_le
    rw [not_lt] at hIc_le
    rcases (Set.ncard_le_one_iff_eq (s := Iᶜ)).1 hIc_le with hIceq | ⟨i, hIceq⟩
    · exact hIc_nonempty.ne_empty hIceq
    · rcases hIinter with ⟨x, hxI, hxIc⟩
      have hIeq : I = ({i} : Set (Fin 4))ᶜ := by
        -- Compare membership on both sides after rewriting `Iᶜ` as the singleton `{i}`.
        ext j
        constructor
        · intro hj
          show j ≠ i
          intro hji
          have hj_not_compl : j ∉ Iᶜ := by simpa [Set.mem_compl_iff] using hj
          have hj_compl : j ∈ Iᶜ := by simpa [hIceq, hji]
          exact hj_not_compl hj_compl
        · intro hj
          by_contra hjI
          have hj_compl : j ∈ Iᶜ := by simpa [Set.mem_compl_iff] using hjI
          have hji : j = i := by simpa [hIceq] using hj_compl
          exact hj hji
      have hxi : x = v i := by
        simpa [hIceq] using hxIc
      have hvi : v i ∈ convexHull ℝ (Quadrilateral.otherVertices v i) := by
        rw [← hxi]
        simpa [hIeq, Quadrilateral.otherVertices_eq_image_compl_singleton] using hxI
      exact hverts i hvi
  have hsum : I.ncard + Iᶜ.ncard = 4 := by
    simpa using Set.ncard_add_ncard_compl I
  have hcard : I.ncard = 2 := by
    omega
  exact ⟨I, hcard, hIinter⟩

/-- Any two-element subset of `Fin 4` can be relabeled as the
alternating pair `{0, 2}` of a permutation. -/
private lemma Quadrilateral.twoTwoSubset_eq_alternatingPairOfPerm
    {I : Set (Fin 4)}
    (hI : I.ncard = 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      I = ({σ 0, σ 2} : Set (Fin 4)) ∧
        Iᶜ = ({σ 1, σ 3} : Set (Fin 4)) := by
  classical
  have hI_toFinset : I.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card' I]
    exact hI
  let sI : Set.powersetCard (Fin 4) 2 := ⟨I.toFinset, hI_toFinset⟩
  let s02 : Set.powersetCard (Fin 4) 2 := ⟨({0, 2} : Finset (Fin 4)), by simp⟩
  let s13 : Set.powersetCard (Fin 4) 2 := ⟨({1, 3} : Finset (Fin 4)), by simp⟩
  have hpre :
      MulAction.IsPretransitive (Equiv.Perm (Fin 4)) (Set.powersetCard (Fin 4) 2) :=
    Set.powersetCard.isPretransitive (α := Fin 4) (n := 2)
  obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq s02 sI
  have hIeq : I = ({σ 0, σ 2} : Set (Fin 4)) := by
    ext i
    -- The pretransitive action sends the standard pair `{0, 2}` to the target subset `I`.
    have hi :=
      congrArg (fun t : Set.powersetCard (Fin 4) 2 => i ∈ (t : Finset (Fin 4))) hσ
    have hi' : i ∈ I ↔ σ⁻¹ i ∈ ({0, 2} : Finset (Fin 4)) := by
      calc
        i ∈ I ↔ i ∈ σ • ({0, 2} : Finset (Fin 4)) := by
          simpa [sI, s02] using hi.symm
        _ ↔ σ⁻¹ i ∈ ({0, 2} : Finset (Fin 4)) := by
          simpa using
            (Finset.smul_mem_smul_finset_iff (a := σ) (b := σ⁻¹ i)
              (s := ({0, 2} : Finset (Fin 4))))
    have hi'' : i ∈ I ↔ σ⁻¹ i = 0 ∨ σ⁻¹ i = 2 := by
      simpa using hi'
    constructor
    · intro hiI
      rcases hi''.mp hiI with h0 | h2
      · left
        simpa using congrArg σ h0
      · right
        simpa using congrArg σ h2
    · rintro (rfl | rfl)
      · exact hi''.mpr (Or.inl (by simp))
      · exact hi''.mpr (Or.inr (by simp))
  have hm : 2 + 2 = Fintype.card (Fin 4) := by
    simp
  have hs13 :
      Set.powersetCard.mulActionHom_compl
        (G := Equiv.Perm (Fin 4)) (α := Fin 4) hm s02 = s13 := by
    apply Subtype.ext
    ext i
    fin_cases i <;>
      simp [s02, s13, Set.powersetCard.coe_mulActionHom_compl]
  have hσcompl :
      σ • s13 =
        Set.powersetCard.mulActionHom_compl
          (G := Equiv.Perm (Fin 4)) (α := Fin 4) hm sI := by
    -- The complement map is equivariant, so the complementary pair moves by the same
    -- permutation.
    simpa [hs13] using congrArg
      (Set.powersetCard.mulActionHom_compl
        (G := Equiv.Perm (Fin 4)) (α := Fin 4) hm) hσ
  have hIc_eq : Iᶜ = ({σ 1, σ 3} : Set (Fin 4)) := by
    ext i
    -- Applying the same transport to complements identifies the remaining alternating pair.
    have hi :=
      congrArg (fun t : Set.powersetCard (Fin 4) 2 => i ∈ (t : Finset (Fin 4))) hσcompl
    have hi' : i ∉ I ↔ σ⁻¹ i ∈ ({1, 3} : Finset (Fin 4)) := by
      calc
        i ∉ I ↔ i ∈ σ • ({1, 3} : Finset (Fin 4)) := by
          simpa [sI, s13, hm, Set.powersetCard.coe_mulActionHom_compl] using hi.symm
        _ ↔ σ⁻¹ i ∈ ({1, 3} : Finset (Fin 4)) := by
          simpa using
            (Finset.smul_mem_smul_finset_iff (a := σ) (b := σ⁻¹ i)
              (s := ({1, 3} : Finset (Fin 4))))
    have hi'' : i ∉ I ↔ σ⁻¹ i = 1 ∨ σ⁻¹ i = 3 := by
      simpa using hi'
    constructor
    · intro hiI
      rcases hi''.mp hiI with h1 | h3
      · left
        simpa using congrArg σ h1
      · right
        simpa using congrArg σ h3
    · rintro (rfl | rfl)
      · exact hi''.mpr (Or.inl (by simp))
      · exact hi''.mpr (Or.inr (by simp))
  exact ⟨σ, hIeq, hIc_eq⟩

/-- After the alternating relabeling, the Radon intersection becomes
the intersection of the two explicit diagonals. -/
private lemma Quadrilateral.radonIntersection_segments
    {v : Fin 4 → (Fin 2 → ℝ)} {I : Set (Fin 4)} {σ : Equiv.Perm (Fin 4)}
    (hIeq : I = ({σ 0, σ 2} : Set (Fin 4)))
    (hIc_eq : Iᶜ = ({σ 1, σ 3} : Set (Fin 4)))
    (hIinter : (convexHull ℝ (v '' I) ∩ convexHull ℝ (v '' Iᶜ)).Nonempty) :
    (segment ℝ ((v ∘ σ) 0) ((v ∘ σ) 2) ∩
        segment ℝ ((v ∘ σ) 1) ((v ∘ σ) 3)).Nonempty := by
  rcases hIinter with ⟨x, hxI, hxIc⟩
  refine ⟨x, ?_, ?_⟩
  · -- The first Radon side is the diagonal through the alternating pair `{0,2}`.
    simpa [hIeq, Function.comp, Set.image_pair, convexHull_pair] using hxI
  · -- The complementary Radon side is the other diagonal through `{1,3}`.
    simpa [hIc_eq, Function.comp, Set.image_pair, convexHull_pair] using hxIc

/-- Each listed quadrilateral vertex belongs to the realized set. -/
lemma Quadrilateral.vertex_mem
    {Q : Set (Fin 2 → ℝ)} {v : Fin 4 → (Fin 2 → ℝ)}
    (hQv : Quadrilateral.HasVertices Q v)
    (i : Fin 4) :
    v i ∈ Q := by
  -- Rewriting by the convex-hull presentation reduces vertex membership to the canonical hull
  -- inclusion.
  rw [hQv]
  exact subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)

/-- Each explicit edge of a quadrilateral witness stays inside the
realized quadrilateral. -/
lemma Quadrilateral.edge_subset
    {Q : Set (Fin 2 → ℝ)} {v : Fin 4 → (Fin 2 → ℝ)}
    (hQv : Quadrilateral.HasVertices Q v)
    (i : Fin 4) :
    Quadrilateral.edge v i ⊆ Q := by
  intro x hx
  rw [hQv]
  exact
    (segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self (i + 1))) hx

/-- A quadrilateral witness spans all of `ℝ²`. -/
lemma IsQuadrilateral.affineSpan_eq_top
    {Q : Set (Fin 2 → ℝ)}
    (hquad : IsQuadrilateral Q) :
    affineSpan ℝ Q = ⊤ := by
  rcases hquad with ⟨v, _, hQv, hverts⟩
  have hnotcol : ¬ Collinear ℝ ({v 0, v 1, v 2} : Set (Fin 2 → ℝ)) :=
    Quadrilateral.firstThree_not_collinear hverts
  have hAff : AffineIndependent ℝ ![v 0, v 1, v 2] :=
    (affineIndependent_iff_not_collinear_set).2 hnotcol
  have htriangleSpan : affineSpan ℝ (Set.range ![v 0, v 1, v 2]) = ⊤ := by
    -- The first three noncollinear vertices already form a full-dimensional triangle in `ℝ²`.
    refine (hAff.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 ?_
    simp
  have hrangeSubset : Set.range ![v 0, v 1, v 2] ⊆ Set.range v := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i <;> exact Set.mem_range_self _
  have htriangleSubset : Set.range ![v 0, v 1, v 2] ⊆ Q := by
    intro x hx
    rw [hQv]
    exact subset_convexHull ℝ (Set.range v) (hrangeSubset hx)
  apply top_unique
  rw [← htriangleSpan]
  exact affineSpan_mono ℝ htriangleSubset

/-- A quadrilateral is a polytope because it is the convex hull of four
listed vertices. -/
lemma IsQuadrilateral.isPolytope
    {Q : Set (Fin 2 → ℝ)}
    (hquad : IsQuadrilateral Q) :
    Q.IsPolytope ℝ := by
  rcases hquad with ⟨v, _, hQv, _⟩
  -- The quadrilateral witness already presents `Q` as the convex hull of a finite set.
  refine ⟨Set.range v, Set.finite_range v, ?_⟩
  simpa [Quadrilateral.HasVertices] using hQv

/-- Every quadrilateral is a polyhedron. -/
lemma IsQuadrilateral.isPolyhedron
    {Q : Set (Fin 2 → ℝ)}
    (hquad : IsQuadrilateral Q) :
    is_polyhedron Q := by
  -- Convert the finite convex-hull presentation into the bounded-polyhedron characterization.
  exact ((polytope_iff_bounded_polyhedron Q).mp (IsQuadrilateral.isPolytope hquad)).1

/-- A quadrilateral is compact because it is the convex hull of four
vertices. -/
lemma IsQuadrilateral.isCompact
    {Q : Set (Fin 2 → ℝ)}
    (hquad : IsQuadrilateral Q) :
    IsCompact Q := by
  rcases hquad with ⟨v, _, hQv, _⟩
  -- Rewriting `Q` as a convex hull of a finite vertex set exposes compactness directly.
  rw [hQv]
  simpa using (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)

/-- Every quadrilateral witness is bounded. -/
lemma IsQuadrilateral.isBounded
    {Q : Set (Fin 2 → ℝ)}
    (hquad : IsQuadrilateral Q) :
    Bornology.IsBounded Q := by
  -- Compactness packages the boundedness needed for later facet-segment arguments.
  exact (IsQuadrilateral.isCompact hquad).isBounded

/-- Membership in the convex hull of four indexed points can be
witnessed by nonnegative weights on all four indices. -/
private lemma Quadrilateral.mem_convexHull_range_fin_four_iff
    {v : Fin 4 → (Fin 2 → ℝ)} {x : (Fin 2 → ℝ)} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ a : Fin 4 → ℝ,
        (∀ i, 0 ≤ a i) ∧
          ∑ i, a i = 1 ∧
            Finset.univ.affineCombination ℝ v a = x := by
  rw [mem_convexHull_range_iff_exists_barycentric_weights_fintype]
  constructor
  · rintro ⟨a, hnonneg, hsum, hx⟩
    refine ⟨a, hnonneg, hsum, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination v a hsum, hx]
  · rintro ⟨a, hnonneg, hsum, hx⟩
    refine ⟨a, hnonneg, hsum, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination v a hsum] at hx
    exact hx.symm

/-- When the alternating diagonals of four extreme points meet, the
segment joining the first two cyclic vertices is a facet of their full-dimensional convex hull. -/
private lemma Quadrilateral.firstEdge_isFacetOf
    {Q : Set (Fin 2 → ℝ)} {v : Fin 4 → (Fin 2 → ℝ)}
    (hvinj : Function.Injective v)
    (hQv : Quadrilateral.HasVertices Q v)
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i))
    (hfull : affineSpan ℝ Q = ⊤)
    (hdiag :
      (segment ℝ (v 0) (v 2) ∩ segment ℝ (v 1) (v 3)).Nonempty) :
    IsFacetOf Q (segment ℝ (v 0) (v 1)) := by
  have h012 : AffineIndependent ℝ ![v 0, v 1, v 2] :=
    (affineIndependent_iff_not_collinear_set).2
      (Quadrilateral.firstThree_not_collinear hverts)
  have hspan012 : affineSpan ℝ (Set.range ![v 0, v 1, v 2]) = ⊤ := by
    refine (h012.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 ?_
    simp
  let b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) := ⟨![v 0, v 1, v 2], h012, hspan012⟩
  have hb0 : b.coord 2 (v 0) = 0 := by
    change b.coord 2 (b 0) = 0
    simp
  have hb1 : b.coord 2 (v 1) = 0 := by
    change b.coord 2 (b 1) = 0
    simp
  have hb2 : b.coord 2 (v 2) = 1 := by
    change b.coord 2 (b 2) = 1
    simp
  rcases hdiag with ⟨q, hq02, hq13⟩
  rw [segment_eq_image_lineMap] at hq02 hq13
  rcases hq02 with ⟨t, ht, htq⟩
  rcases hq13 with ⟨s, hs, hsq⟩
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hq0 : q = v 0 := by
      rw [← htq]
      simp [ht0]
    have hv0seg : v 0 ∈ segment ℝ (v 1) (v 3) := by
      rw [← hq0]
      rw [← hsq]
      exact lineMap_mem_segment ℝ (v 1) (v 3) hs
    have hsegSubset :
        segment ℝ (v 1) (v 3) ⊆ convexHull ℝ (Quadrilateral.otherVertices v 0) :=
      segment_subset_convexHull
        (Quadrilateral.mem_otherVertices (i := 0) (j := 1) (by decide))
        (Quadrilateral.mem_otherVertices (i := 0) (j := 3) (by decide))
    exact hverts 0 (hsegSubset hv0seg)
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hq1 : q = v 1 := by
      rw [← hsq]
      simp [hs0]
    have hv1seg : v 1 ∈ segment ℝ (v 0) (v 2) := by
      rw [← hq1]
      rw [← htq]
      exact lineMap_mem_segment ℝ (v 0) (v 2) ht
    have hsegSubset :
        segment ℝ (v 0) (v 2) ⊆ convexHull ℝ (Quadrilateral.otherVertices v 1) :=
      segment_subset_convexHull
        (Quadrilateral.mem_otherVertices (i := 1) (j := 0) (by decide))
        (Quadrilateral.mem_otherVertices (i := 1) (j := 2) (by decide))
    exact hverts 1 (hsegSubset hv1seg)
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne)
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs_ne)
  have hcoord_inter : t = s * b.coord 2 (v 3) := by
    calc
      t = b.coord 2 (AffineMap.lineMap (v 0) (v 2) t) := by
        rw [AffineMap.apply_lineMap, hb0, hb2]
        simp [AffineMap.lineMap_apply_module]
      _ = b.coord 2 q := congrArg (b.coord 2) htq
      _ = b.coord 2 (AffineMap.lineMap (v 1) (v 3) s) :=
        congrArg (b.coord 2) hsq.symm
      _ = s * b.coord 2 (v 3) := by
        rw [AffineMap.apply_lineMap, hb1]
        simp [AffineMap.lineMap_apply_module]
  have hb3_pos : 0 < b.coord 2 (v 3) := by
    nlinarith
  have hcoord_vertex_nonneg : ∀ i : Fin 4, 0 ≤ b.coord 2 (v i) := by
    intro i
    fin_cases i
    · simp [hb0]
    · simp [hb1]
    · simp [hb2]
    · exact hb3_pos.le
  have hcoord_nonneg : ∀ {x : (Fin 2 → ℝ)}, x ∈ Q → 0 ≤ b.coord 2 x := by
    intro x hx
    rw [hQv] at hx
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (b.coord 2)) hx
    rintro _ ⟨i, rfl⟩
    exact hcoord_vertex_nonneg i
  have hcoord_linear : ∀ x : (Fin 2 → ℝ), b.coord 2 x = (b.coord 2).linear x + b.coord 2 0 := by
    intro x
    simpa using (b.coord 2).map_vadd 0 x
  let l : StrongDual ℝ (Fin 2 → ℝ) :=
    ⟨-(b.coord 2).linear, (-(b.coord 2).linear).continuous_of_finiteDimensional⟩
  have hexposed : segment ℝ (v 0) (v 1) = l.toExposed Q := by
    ext x
    constructor
    · intro hx
      have hxQ : x ∈ Q := Quadrilateral.edge_subset hQv 0 (by simpa [Quadrilateral.edge] using hx)
      have hcx_zero : b.coord 2 x = 0 := by
        rw [segment_eq_image_lineMap] at hx
        rcases hx with ⟨r, hr, rfl⟩
        rw [AffineMap.apply_lineMap, hb0, hb1]
        simp
      refine ⟨hxQ, ?_⟩
      intro y hyQ
      have hcy_nonneg : 0 ≤ b.coord 2 y := hcoord_nonneg hyQ
      change -(b.coord 2).linear y ≤ -(b.coord 2).linear x
      linarith [hcoord_linear x, hcoord_linear y]
    · intro hx
      have hcx_nonneg : 0 ≤ b.coord 2 x := hcoord_nonneg hx.1
      have hv0Q : v 0 ∈ Q := Quadrilateral.vertex_mem hQv 0
      have hcx_nonpos : b.coord 2 x ≤ 0 := by
        have hmax := hx.2 (v 0) hv0Q
        change -(b.coord 2).linear (v 0) ≤ -(b.coord 2).linear x at hmax
        linarith [hcoord_linear x, hcoord_linear (v 0), hb0]
      have hcx_zero : b.coord 2 x = 0 := le_antisymm hcx_nonpos hcx_nonneg
      have hxHull : x ∈ convexHull ℝ (Set.range v) := by
        have hQv_eq : Q = convexHull ℝ (Set.range v) := hQv
        rw [← hQv_eq]
        exact hx.1
      rcases Quadrilateral.mem_convexHull_range_fin_four_iff.mp hxHull with
        ⟨a, ha_nonneg, ha_sum, ha_comb⟩
      have hcoord_comb :
          b.coord 2 (Finset.univ.affineCombination ℝ v a) =
            ∑ i, a i * b.coord 2 (v i) := by
        calc
          b.coord 2 (Finset.univ.affineCombination ℝ v a) =
              Finset.univ.affineCombination ℝ ((b.coord 2) ∘ v) a :=
            Finset.univ.map_affineCombination v a ha_sum (b.coord 2)
          _ = ∑ i, a i * b.coord 2 (v i) := by
            rw [Finset.univ.affineCombination_eq_linear_combination _ _ ha_sum]
            simp [smul_eq_mul]
      have hweighted_zero : ∑ i, a i * b.coord 2 (v i) = 0 := by
        rw [← hcoord_comb, ha_comb, hcx_zero]
      have ha2_zero : a 2 = 0 := by
        rw [Fin.sum_univ_four, hb0, hb1, hb2] at hweighted_zero
        have ha2_nonneg : 0 ≤ a 2 := ha_nonneg 2
        have ha3_nonneg : 0 ≤ a 3 * b.coord 2 (v 3) :=
          mul_nonneg (ha_nonneg 3) hb3_pos.le
        nlinarith
      have ha3_zero : a 3 = 0 := by
        rw [Fin.sum_univ_four, hb0, hb1, hb2, ha2_zero] at hweighted_zero
        have ha3_nonneg : 0 ≤ a 3 := ha_nonneg 3
        nlinarith
      have ha01_sum : a 0 + a 1 = 1 := by
        rw [Fin.sum_univ_four, ha2_zero, ha3_zero] at ha_sum
        linarith
      rw [segment_eq_image_lineMap]
      refine ⟨a 1, ⟨ha_nonneg 1, ?_⟩, ?_⟩
      · linarith [ha_nonneg 0]
      · rw [AffineMap.lineMap_apply_module]
        have hcomb_linear :
            a 0 • v 0 + a 1 • v 1 + a 2 • v 2 + a 3 • v 3 = x := by
          simpa [Finset.affineCombination_eq_linear_combination, ha_sum, Fin.sum_univ_four]
            using ha_comb
        rw [ha2_zero, ha3_zero] at hcomb_linear
        simp only [zero_smul, add_zero] at hcomb_linear
        rw [← hcomb_linear]
        have ha0_eq : 1 - a 1 = a 0 := by
          linarith
        rw [ha0_eq]
  have hsegment_nonempty : (segment ℝ (v 0) (v 1)).Nonempty :=
    ⟨v 0, left_mem_segment ℝ (v 0) (v 1)⟩
  have hsegment_dim :
      Module.finrank ℝ (affineSpan ℝ (segment ℝ (v 0) (v 1))).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_segment]
    apply finrank_span_singleton
    apply sub_ne_zero.mpr
    intro hv
    have h10 : (1 : Fin 4) = 0 := hvinj hv
    norm_num at h10
  -- The exposed edge has dimension one, hence codimension one in the full-dimensional plane.
  refine (isFacetOf_iff).2 ⟨hsegment_nonempty, ?_, ?_⟩
  · rw [hexposed]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [hsegment_dim, hfull, AffineSubspace.direction_top]
    simp

/-- Every cyclic edge of an extreme four-point family whose alternating
diagonals meet is a facet of its full-dimensional convex hull. -/
lemma Quadrilateral.edge_isFacetOf
    {Q : Set (Fin 2 → ℝ)} {v : Fin 4 → (Fin 2 → ℝ)}
    (hvinj : Function.Injective v)
    (hQv : Quadrilateral.HasVertices Q v)
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i))
    (hfull : affineSpan ℝ Q = ⊤)
    (hdiag :
      (segment ℝ (v 0) (v 2) ∩ segment ℝ (v 1) (v 3)).Nonempty)
    (i : Fin 4) :
    IsFacetOf Q (Quadrilateral.edge v i) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.addRight i
  let u : Fin 4 → (Fin 2 → ℝ) := v ∘ σ
  have huinj : Function.Injective u := hvinj.comp σ.injective
  have hQu : Quadrilateral.HasVertices Q u :=
    Quadrilateral.hasVertices_comp_perm σ hQv
  have huverts :
      ∀ j : Fin 4, u j ∉ convexHull ℝ (Quadrilateral.otherVertices u j) :=
    Quadrilateral.extreme_comp_perm σ hverts
  have hdiagSwap :
      (segment ℝ (v 1) (v 3) ∩ segment ℝ (v 0) (v 2)).Nonempty := by
    rcases hdiag with ⟨x, hx02, hx13⟩
    exact ⟨x, hx13, hx02⟩
  have hudiag :
      (segment ℝ (u 0) (u 2) ∩ segment ℝ (u 1) (u 3)).Nonempty := by
    fin_cases i
    · simpa [u, σ] using hdiag
    · simpa [u, σ, segment_symm] using hdiagSwap
    · simpa [u, σ, segment_symm] using hdiag
    · simpa [u, σ, segment_symm] using hdiagSwap
  have huFacet : IsFacetOf Q (segment ℝ (u 0) (u 1)) :=
    Quadrilateral.firstEdge_isFacetOf huinj hQu huverts hfull hudiag
  simpa [Quadrilateral.edge, u, σ, add_comm, add_left_comm, add_assoc] using huFacet

/-- The four cyclic edges of a convex-independent four-point family are
pairwise distinct. -/
lemma Quadrilateral.edge_injective
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i)) :
    Function.Injective (Quadrilateral.edge v) := by
  have hci : ConvexIndependent ℝ v := Quadrilateral.convexIndependent_of_extreme hverts
  intro i j hij
  have hiEdge : v i ∈ Quadrilateral.edge v j := by
    rw [← hij]
    exact left_mem_segment ℝ (v i) (v (i + 1))
  have hiHull : v i ∈ convexHull ℝ (v '' ({j, j + 1} : Set (Fin 4))) := by
    simpa [Quadrilateral.edge, Set.image_pair, convexHull_pair] using hiEdge
  have hiIndex : i ∈ ({j, j + 1} : Set (Fin 4)) :=
    (hci.mem_convexHull_iff ({j, j + 1} : Set (Fin 4)) i).mp hiHull
  have hiNextEdge : v (i + 1) ∈ Quadrilateral.edge v j := by
    rw [← hij]
    exact right_mem_segment ℝ (v i) (v (i + 1))
  have hiNextHull :
      v (i + 1) ∈ convexHull ℝ (v '' ({j, j + 1} : Set (Fin 4))) := by
    simpa [Quadrilateral.edge, Set.image_pair, convexHull_pair] using hiNextEdge
  have hiNextIndex : i + 1 ∈ ({j, j + 1} : Set (Fin 4)) :=
    (hci.mem_convexHull_iff ({j, j + 1} : Set (Fin 4)) (i + 1)).mp hiNextHull
  fin_cases i <;> fin_cases j <;> simp_all

/-- Any three distinct members of an extreme four-point family are noncollinear. -/
lemma Quadrilateral.three_not_collinear
    {v : Fin 4 → (Fin 2 → ℝ)}
    (hverts : ∀ i : Fin 4, v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i))
    {i j k : Fin 4}
    (hij : i ≠ j)
    (hik : i ≠ k)
    (hjk : j ≠ k) :
    ¬ Collinear ℝ ({v i, v j, v k} : Set (Fin 2 → ℝ)) := by
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with hij_between | hjk_between | hki_between
  · -- If `v j` lies between the other two points, it belongs to the hull omitting `j`.
    have hseg : v j ∈ segment ℝ (v i) (v k) :=
      (mem_segment_iff_wbtw).2 hij_between
    exact hverts j (segment_subset_convexHull
      (Quadrilateral.mem_otherVertices hij)
      (Quadrilateral.mem_otherVertices hjk.symm) hseg)
  · -- The second ordering puts `v k` in the hull omitting `k`.
    have hseg : v k ∈ segment ℝ (v j) (v i) :=
      (mem_segment_iff_wbtw).2 hjk_between
    exact hverts k (segment_subset_convexHull
      (Quadrilateral.mem_otherVertices hjk)
      (Quadrilateral.mem_otherVertices hik) hseg)
  · -- The final ordering puts `v i` in the hull omitting `i`.
    have hseg : v i ∈ segment ℝ (v k) (v j) :=
      (mem_segment_iff_wbtw).2 hki_between
    exact hverts i (segment_subset_convexHull
      (Quadrilateral.mem_otherVertices hik.symm)
      (Quadrilateral.mem_otherVertices hij.symm) hseg)

/-- The vertices of a quadrilateral can be numbered so that consecutive vertices join
to form its four distinct cyclic edge facets. -/
theorem Quadrilateral.exists_cyclicFacets
    {Q : Set (Fin 2 → ℝ)} (hquad : IsQuadrilateral Q) :
    ∃ w : Fin 4 → (Fin 2 → ℝ),
      Function.Injective w ∧ Quadrilateral.HasVertices Q w ∧
      (∀ i, w i ∉ convexHull ℝ (Quadrilateral.otherVertices w i)) ∧
      ∃ F : Fin 4 → {G : Set (Fin 2 → ℝ) // IsFacetOf Q G},
        Function.Injective F ∧ ∀ i, (F i).1 = Quadrilateral.edge w i := by
  have hfull := hquad.affineSpan_eq_top
  rcases hquad with ⟨v, hvinj, hQv, hverts⟩
  have hRadon :
      ∃ I : Set (Fin 4),
        I.ncard = 2 ∧
          (convexHull ℝ (v '' I) ∩ convexHull ℝ (v '' Iᶜ)).Nonempty :=
    Quadrilateral.radonPartition_twoTwo hverts
  rcases hRadon with ⟨I, hIcard, hIinter⟩
  rcases Quadrilateral.twoTwoSubset_eq_alternatingPairOfPerm hIcard with ⟨σ, hIeq, hIc_eq⟩
  let w : Fin 4 → (Fin 2 → ℝ) := v ∘ σ
  have hwinj : Function.Injective w := hvinj.comp σ.injective
  have hQw : Quadrilateral.HasVertices Q w :=
    Quadrilateral.hasVertices_comp_perm σ hQv
  have hwverts :
      ∀ i : Fin 4, w i ∉ convexHull ℝ (Quadrilateral.otherVertices w i) :=
    Quadrilateral.extreme_comp_perm σ hverts
  have hdiagInter :
      (segment ℝ (w 0) (w 2) ∩ segment ℝ (w 1) (w 3)).Nonempty := by
    -- Rewrite the Radon partition through the alternating relabeling before starting geometry.
    simpa [w] using Quadrilateral.radonIntersection_segments hIeq hIc_eq hIinter
  have hedgeFacet : ∀ i : Fin 4, IsFacetOf Q (Quadrilateral.edge w i) := by
    intro i
    exact Quadrilateral.edge_isFacetOf hwinj hQw hwverts hfull hdiagInter i
  have hedgeInj : Function.Injective (Quadrilateral.edge w) :=
    Quadrilateral.edge_injective hwverts
  let F : Fin 4 → {G : Set (Fin 2 → ℝ) // IsFacetOf Q G} :=
    fun i ↦ ⟨Quadrilateral.edge w i, hedgeFacet i⟩
  have hFinj : Function.Injective F := by
    intro i j hij
    apply hedgeInj
    exact congrArg Subtype.val hij
  exact ⟨w, hwinj, hQw, hwverts, F, hFinj, fun _ ↦ rfl⟩
