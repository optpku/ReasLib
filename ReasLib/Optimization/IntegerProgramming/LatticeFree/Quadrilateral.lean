/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Quadrilateral
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.Maximal
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetInterior
import ReasLib.Optimization.IntegerProgramming.IntegerVectorParity
import ReasLib.Optimization.IntegerProgramming.LatticeTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Boundary lattice points of maximal lattice-free quadrilaterals

A maximal lattice-free quadrilateral in the plane has exactly four
boundary lattice points, one in the relative interior of each edge.
The four points represent distinct parity classes and form the vertices
of a unit-area parallelogram.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.5.
-/

public section

open scoped Pointwise Matrix IntegerVectorNotation

/-- The integral points lying on the frontier of a set in finite-dimensional real coordinate space. -/
@[expose] def LatticeFree.boundaryIntegerPoints {n : ℕ} (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  frontier Q ∩ integerVectors n

/-- A point is a boundary lattice point exactly when it lies on the frontier and in the embedded
integer lattice. -/
theorem LatticeFree.mem_boundaryIntegerPoints_iff {n : ℕ}
    {Q : Set (Fin n → ℝ)} {x : (Fin n → ℝ)} :
    x ∈ LatticeFree.boundaryIntegerPoints Q ↔ x ∈ frontier Q ∧ x ∈ integerVectors n :=
  Iff.rfl

/-- For closed `Q`, every boundary lattice point of `Q` lies in `Q`. -/
lemma LatticeFree.boundaryIntegerPoints_subset_of_isClosed {n : ℕ}
    {Q : Set (Fin n → ℝ)}
    (hclosed : IsClosed Q) :
    LatticeFree.boundaryIntegerPoints Q ⊆ Q := by
  -- Closedness collapses the frontier inclusion `frontier Q ⊆ closure Q` back to membership in
  -- `Q`.
  intro x hx
  have hxClosure : x ∈ closure Q := frontier_subset_closure hx.1
  simpa [hclosed.closure_eq] using hxClosure

/-- The boundary lattice points of `Q` are the vertices of a unit-area parallelogram. -/
@[expose] def LatticeFree.BoundaryIntegerPointsFormUnitAreaParallelogram (Q : Set (Fin 2 → ℝ)) : Prop :=
  ∃ v : Fin 4 → (Fin 2 → ℝ),
    LatticeFree.boundaryIntegerPoints Q = Set.range v ∧
      Quadrilateral.IsUnitAreaParallelogram v

/-- `LatticeFree.BoundaryIntegerPointsFormUnitAreaParallelogram Q` unfolds to a `Fin 4`-indexed
enumeration of the boundary lattice points whose vertices form a unit-area parallelogram. -/
theorem LatticeFree.boundaryIntegerPointsFormUnitAreaParallelogram_iff
    {Q : Set (Fin 2 → ℝ)} :
    LatticeFree.BoundaryIntegerPointsFormUnitAreaParallelogram Q ↔
      ∃ v : Fin 4 → (Fin 2 → ℝ),
        LatticeFree.boundaryIntegerPoints Q = Set.range v ∧
          Quadrilateral.IsUnitAreaParallelogram v :=
  Iff.rfl

/-- For a parity-surjective family of lattice points in the intrinsic interiors of distinct facets
of a full-dimensional lattice-free polyhedron, each lattice point on an indexed facet that
shares its representative’s parity is that representative. -/
private lemma LatticeFree.integerPoint_eq_facetWitness_of_paritySurjective
    {K : Set (Fin 2 → ℝ)}
    (hpoly : is_polyhedron K)
    (hconv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤)
    (hfree : is_lattice_free K)
    (F : Fin 4 → {G : Set (Fin 2 → ℝ) // IsFacetOf K G})
    (hFinj : Function.Injective F)
    (z : Fin 4 → Fin 2 → ℤ)
    (hz : ∀ i, (Int.cast ∘ z i) ∈ intrinsicInterior ℝ (F i).1)
    (hparitySurj : Function.Surjective
      (fun i : Fin 4 ↦ fun k : Fin 2 ↦ (z i k : ZMod 2)))
    (i : Fin 4)
    (x : Fin 2 → ℤ)
    (hxF : (Int.cast ∘ x) ∈ (F i).1)
    (hxParity :
      (fun k : Fin 2 ↦ (x k : ZMod 2)) =
        fun k : Fin 2 ↦ (z i k : ZMod 2)) :
    x = z i := by
  let distance : (Fin 2 → ℤ) → ℕ := fun u ↦
    (u 0 - z i 0).natAbs + (u 1 - z i 1).natAbs
  let P : ℕ → Prop := fun n ↦
    ∀ u : Fin 2 → ℤ,
      distance u = n →
        (Int.cast ∘ u) ∈ (F i).1 →
          (fun k : Fin 2 ↦ (u k : ZMod 2)) =
            (fun k : Fin 2 ↦ (z i k : ZMod 2)) →
            u = z i
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro u huDistance huF huParity
        by_cases huEq : u = z i
        · exact huEq
        have hmidLattice :
            midpoint ℝ (Int.cast ∘ u) (Int.cast ∘ z i) ∈ ℤ^2 :=
          sameParity_midpoint_memIntegerLattice (fun k ↦ congrFun huParity k)
        rcases (mem_integerVectors_iff.mp hmidLattice) with ⟨m, hmEq⟩
        have hmReal :
            (Int.cast ∘ m) = midpoint ℝ (Int.cast ∘ u) (Int.cast ∘ z i) :=
          hmEq.symm
        have hFiConvex : Convex ℝ (F i).1 :=
          (F i).2.2.1.convex hconv
        have hziF : (Int.cast ∘ z i) ∈ (F i).1 :=
          intrinsicInterior_subset (hz i)
        have hmFi : (Int.cast ∘ m) ∈ (F i).1 := by
          rw [hmReal]
          exact hFiConvex.segment_subset huF hziF
            (midpoint_mem_segment (𝕜 := ℝ) (Int.cast ∘ u) (Int.cast ∘ z i))
        rcases hparitySurj (fun k : Fin 2 ↦ (m k : ZMod 2)) with ⟨j, hjParity⟩
        have hmFj : (Int.cast ∘ m) ∈ (F j).1 := by
          by_contra hmNotFj
          have hmK : (Int.cast ∘ m) ∈ K := (F i).2.2.1.subset hmFi
          have hmidInterior :
              midpoint ℝ (Int.cast ∘ m) (Int.cast ∘ z j) ∈ interior K :=
            midpoint_memInterior_of_mem_notMem_facet hpoly hconv hfull (F j).2
              hmK hmNotFj (hz j)
          have hmidInteger :
              midpoint ℝ (Int.cast ∘ m) (Int.cast ∘ z j) ∈ ℤ^2 :=
            sameParity_midpoint_memIntegerLattice
              (fun k ↦ congrFun hjParity k |>.symm)
          exact hfree.not_mem_interior hmidInteger hmidInterior
        have hziFj : (Int.cast ∘ z i) ∈ (F j).1 := by
          have huK : (Int.cast ∘ u) ∈ K := (F i).2.2.1.subset huF
          have hziK : (Int.cast ∘ z i) ∈ K := (F i).2.2.1.subset hziF
          have hmidFj :
              midpoint ℝ (Int.cast ∘ u) (Int.cast ∘ z i) ∈ (F j).1 := by
            rw [← hmReal]
            exact hmFj
          exact (F j).2.2.1.isExtreme.right_mem_of_mem_openSegment huK hziK hmidFj
            (midpoint_mem_openSegment (𝕜 := ℝ) (Int.cast ∘ u) (Int.cast ∘ z i))
        have hFiSubsetFj : (F i).1 ⊆ (F j).1 :=
          subset_extreme_of_intrinsicInterior_mem (F i).2.2.1.subset (hz i)
            (F j).2.2.1.isExtreme hziFj
        have hFij : (F i).1 = (F j).1 :=
          isFacetOf_eq_of_subset_of_is_polyhedron hpoly (F i).2 (F j).2 hFiSubsetFj
        have hij : i = j := by
          apply hFinj
          exact Subtype.ext hFij
        have hmParity :
            (fun k : Fin 2 ↦ (m k : ZMod 2)) =
              fun k : Fin 2 ↦ (z i k : ZMod 2) := by
          rw [hij]
          exact hjParity.symm
        have hmCoord : ∀ k : Fin 2,
            (m k : ℝ) = ((u k : ℝ) + (z i k : ℝ)) / 2 := by
          intro k
          have hk := congrFun hmReal k
          simp [midpoint, AffineMap.lineMap_apply_module] at hk
          linarith
        have hdouble : ∀ k : Fin 2,
            u k - z i k = 2 * (m k - z i k) := by
          intro k
          have hreal :
              ((u k - z i k : ℤ) : ℝ) = ((2 * (m k - z i k) : ℤ) : ℝ) := by
            push_cast
            rw [hmCoord]
            ring
          exact_mod_cast hreal
        have hdistanceDouble : distance u = 2 * distance m := by
          simp only [distance]
          rw [hdouble 0, hdouble 1, Int.natAbs_mul, Int.natAbs_mul]
          norm_num
          omega
        have hdistancePos : 0 < distance u := by
          by_contra hnotPos
          have hzero : distance u = 0 := Nat.eq_zero_of_not_pos hnotPos
          apply huEq
          funext k
          fin_cases k
          · have hcoordZero : (u 0 - z i 0).natAbs = 0 := by
              simp only [distance] at hzero
              omega
            exact sub_eq_zero.mp (by simpa using hcoordZero)
          · have hcoordZero : (u 1 - z i 1).natAbs = 0 := by
              simp only [distance] at hzero
              omega
            exact sub_eq_zero.mp (by simpa using hcoordZero)
        have hmDistanceLt : distance m < n := by
          rw [← huDistance]
          omega
        have hmEqWitness : m = z i :=
          ih (distance m) hmDistanceLt m rfl hmFi hmParity
        funext k
        have hk := congrFun hmReal k
        rw [hmEqWitness] at hk
        simp [midpoint, AffineMap.lineMap_apply_module] at hk
        exact_mod_cast (show (u k : ℝ) = (z i k : ℝ) by linarith)
  exact hP (distance x) x rfl hxF hxParity

/-- Boundary lattice points enumerated by their four distinct supporting facets. -/
private lemma LatticeFree.boundaryLatticeWitnesses
    {Q : Set (Fin 2 → ℝ)} (hQ : is_maximal_lattice_free Q) (hquad : IsQuadrilateral Q) :
    ∃ z : Fin 4 → Fin 2 → ℤ, LatticeFree.boundaryIntegerPoints Q = Set.range (fun i ↦ (Int.cast ∘ z i : (Fin 2 → ℝ))) ∧
      ConvexIndependent ℝ (fun i ↦ (Int.cast ∘ z i : (Fin 2 → ℝ))) ∧
      Function.Injective (fun i ↦ (Int.cast ∘ z i : (Fin 2 → ℝ))) := by
  classical
  have hfull := IsQuadrilateral.affineSpan_eq_top hquad
  have hpoly := IsQuadrilateral.isPolyhedron hquad
  have hconv := is_maximal_lattice_free.convex hQ
  have hfree := is_maximal_lattice_free.lattice_free hQ
  have hclosed := maximalLatticeFree_isClosed hfull hQ
  obtain ⟨_, _, _, _, F, hFinj, _⟩ := Quadrilateral.exists_cyclicFacets hquad
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp hQ with
    ⟨_, _, hfacetWitness⟩
  let allWitness : {G : Set (Fin 2 → ℝ) // IsFacetOf Q G} → Fin 2 → ℤ :=
    fun G ↦ Classical.choose (hfacetWitness G.1 G.2)
  have hallWitness : ∀ G, (Int.cast ∘ allWitness G) ∈ intrinsicInterior ℝ G.1 := by
    intro G
    exact Classical.choose_spec (hfacetWitness G.1 G.2)
  let z : Fin 4 → Fin 2 → ℤ := fun i ↦ allWitness (F i)
  have hz : ∀ i, (Int.cast ∘ z i) ∈ intrinsicInterior ℝ (F i).1 := by
    intro i
    exact hallWitness (F i)
  let parity : Fin 4 → Fin 2 → ZMod 2 :=
    fun i k ↦ (z i k : ZMod 2)
  have hallParityInj : Function.Injective
      (fun G : {G : Set (Fin 2 → ℝ) // IsFacetOf Q G} ↦
        fun k : Fin 2 ↦ (allWitness G k : ZMod 2)) :=
    facetParityClass_injective hpoly hconv hfull hfree allWitness hallWitness
  have hparityInj : Function.Injective parity := by
    intro i j hij
    apply hFinj
    apply hallParityInj
    simpa [parity, z] using hij
  have hparityBij : Function.Bijective parity := by
    apply (Fintype.bijective_iff_injective_and_card parity).2
    refine ⟨hparityInj, ?_⟩
    simp [ZMod.card]
  have hboundaryRange :
      LatticeFree.boundaryIntegerPoints Q = Set.range (fun i ↦ Int.cast ∘ z i) := by
    ext x
    constructor
    · intro hx
      rcases (mem_integerVectors_iff.mp hx.2) with ⟨u, rfl⟩
      rcases hparityBij.2 (fun k : Fin 2 ↦ (u k : ZMod 2)) with ⟨i, hiParity⟩
      have huQ : (Int.cast ∘ u) ∈ Q :=
        LatticeFree.boundaryIntegerPoints_subset_of_isClosed hclosed hx
      have huFi : (Int.cast ∘ u) ∈ (F i).1 := by
        by_contra huNotFi
        have hmidInterior :
            midpoint ℝ (Int.cast ∘ u) (Int.cast ∘ z i) ∈ interior Q :=
          midpoint_memInterior_of_mem_notMem_facet hpoly hconv hfull (F i).2
            huQ huNotFi (hz i)
        have hmidInteger :
            midpoint ℝ (Int.cast ∘ u) (Int.cast ∘ z i) ∈ ℤ^2 :=
          sameParity_midpoint_memIntegerLattice
            (fun k ↦ congrFun hiParity k |>.symm)
        exact hfree.not_mem_interior hmidInteger hmidInterior
      have huParity :
          (fun k : Fin 2 ↦ (u k : ZMod 2)) =
            fun k : Fin 2 ↦ (z i k : ZMod 2) := by
        simpa [parity] using hiParity.symm
      have huEq : u = z i :=
        LatticeFree.integerPoint_eq_facetWitness_of_paritySurjective hpoly hconv hfull hfree
          F hFinj z hz hparityBij.2 i u huFi huParity
      have hcastEq : (Int.cast ∘ u : (Fin 2 → ℝ)) = Int.cast ∘ z i := by
        rw [huEq]
      exact ⟨i, hcastEq.symm⟩
    · rintro ⟨i, rfl⟩
      have hziLattice : (Int.cast ∘ z i) ∈ ℤ^2 :=
        (mem_integerVectors_iff).2 ⟨z i, rfl⟩
      have hziQ : (Int.cast ∘ z i) ∈ Q :=
        (F i).2.2.1.subset (intrinsicInterior_subset (hz i))
      have hziFrontier : (Int.cast ∘ z i) ∈ frontier Q :=
        (mem_frontier_iff_notMem_interior hziQ).2
          (hfree.not_mem_interior hziLattice)
      exact ⟨hziFrontier, hziLattice⟩
  have hzRealInj : Function.Injective (fun i : Fin 4 ↦ (Int.cast ∘ z i : (Fin 2 → ℝ))) := by
    intro i j hij
    apply hparityInj
    funext k
    have hk := congrFun hij k
    change (z i k : ℝ) = (z j k : ℝ) at hk
    have hzk : z i k = z j k := by
      exact_mod_cast hk
    change (z i k : ZMod 2) = (z j k : ZMod 2)
    rw [hzk]
  exact ⟨z, hboundaryRange, facetInteriorWitnesses_convexIndependent hpoly hconv F hFinj _ hz, hzRealInj⟩

/-- A maximal lattice-free planar quadrilateral has exactly four lattice points on its frontier. -/
theorem LatticeFree.boundaryIntegerPoints_encard_of_maximal_quadrilateral
    {Q : Set (Fin 2 → ℝ)}
    (hQ : is_maximal_lattice_free Q)
    (hquad : IsQuadrilateral Q) :
    (LatticeFree.boundaryIntegerPoints Q).encard = 4 := by
  obtain ⟨z, hboundaryRange, _, hzRealInj⟩ := LatticeFree.boundaryLatticeWitnesses hQ hquad
  rw [hboundaryRange, ← Set.image_univ]
  rw [hzRealInj.encard_image, Set.encard_univ]
  simp

/-- The frontier lattice points of a maximal lattice-free planar quadrilateral are precisely
the vertices of a parallelogram of area one. -/
theorem LatticeFree.boundaryIntegerPoints_form_unitAreaParallelogram
    {Q : Set (Fin 2 → ℝ)}
    (hQ : is_maximal_lattice_free Q)
    (hquad : IsQuadrilateral Q) :
    LatticeFree.BoundaryIntegerPointsFormUnitAreaParallelogram Q := by
  classical
  obtain ⟨z, hboundary, hind, hinj⟩ := LatticeFree.boundaryLatticeWitnesses hQ hquad
  let v : Fin 4 → (Fin 2 → ℝ) := fun i ↦ Int.cast ∘ z i
  change LatticeFree.boundaryIntegerPoints Q = Set.range v at hboundary
  change ConvexIndependent ℝ v at hind
  have hverts (i : Fin 4) : v i ∉ convexHull ℝ (Quadrilateral.otherVertices v i) := by
    rw [Quadrilateral.otherVertices_eq_image_compl_singleton]
    exact fun h ↦ (hind _ i h) rfl
  have hclosed := IsQuadrilateral.isCompact hquad |>.isClosed
  have hQv (i : Fin 4) : v i ∈ Q := by
    apply LatticeFree.boundaryIntegerPoints_subset_of_isClosed hclosed
    rw [hboundary]; exact ⟨i,rfl⟩
  have htri (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      |PlanarTriangle.det (v i) (v j) (v k)| = 1 := by
    apply LatticeTriangle.abs_det_eq_one
    · exact PlanarTriangle.det_ne_zero_of_not_collinear (Quadrilateral.three_not_collinear hverts hij hik hjk)
    · intro p hp
      let I : Set (Fin 4) := {i,j,k}
      have heq : Set.range ![v i, v j, v k] = v '' I := by
        ext y; simp [I, Matrix.range_cons, Set.image_insert_eq]; tauto
      change (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range ![v i, v j, v k]) at hp
      rw [heq] at hp
      have hpQ := convexHull_min (s := v '' I) (t := Q)
        (by rintro _ ⟨l, _, rfl⟩; exact hQv l) (is_maximal_lattice_free.convex hQ) hp
      have hpZ : (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ ℤ^2 := mem_integerVectors_iff.mpr ⟨p, rfl⟩
      have hpB : (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ LatticeFree.boundaryIntegerPoints Q :=
        ⟨(mem_frontier_iff_notMem_interior hpQ).2 ((is_maximal_lattice_free.lattice_free hQ).not_mem_interior hpZ), hpZ⟩
      rw [hboundary] at hpB
      obtain ⟨l, hl⟩ := hpB
      rw [← hl] at hp
      have hlI := hind I l hp
      have hpz : p = z l := by
        funext t
        have h := congrFun hl t
        change (z l t : ℝ) = (p t : ℝ) at h
        exact_mod_cast h.symm
      rcases (show l = i ∨ l = j ∨ l = k from hlI) with rfl | rfl | rfl <;> tauto
  let a := PlanarTriangle.det (v 1) (v 2) (v 3)
  let b := -PlanarTriangle.det (v 0) (v 2) (v 3)
  let c := PlanarTriangle.det (v 0) (v 1) (v 3)
  let d := -PlanarTriangle.det (v 0) (v 1) (v 2)
  have hs : a + b + c + d = 0 := by dsimp [a,b,c,d,PlanarTriangle.det]; ring
  have hv (j : Fin 2) : a * v 0 j + b * v 1 j + c * v 2 j + d * v 3 j = 0 := by
    fin_cases j <;> dsimp [a,b,c,d,PlanarTriangle.det] <;> ring
  have signs {x : ℝ} (hx : |x| = 1) : x = 1 ∨ x = -1 := by
    rcases le_total 0 x with h | h
    · left; rwa [abs_of_nonneg h] at hx
    · right; rw [abs_of_nonpos h] at hx; linarith
  have ha := signs (htri 1 2 3 (by decide) (by decide) (by decide))
  have hb := signs (x := b) (by simpa [b] using htri 0 2 3 (by decide) (by decide) (by decide))
  have hc := signs (htri 0 1 3 (by decide) (by decide) (by decide))
  have hd := signs (x := d) (by simpa [d] using htri 0 1 2 (by decide) (by decide) (by decide))
  change a = 1 ∨ a = -1 at ha
  change c = 1 ∨ c = -1 at hc
  have hop : v 0 + v 1 = v 2 + v 3 ∨ v 0 + v 2 = v 1 + v 3 ∨ v 0 + v 3 = v 1 + v 2 := by
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> rcases hd with hd|hd
    all_goals simp only [ha,hb,hc,hd,one_mul,neg_one_mul] at hs hv
    all_goals try (exfalso; norm_num at hs; done)
    all_goals first
      | left; ext j; exact (by change v 0 j + v 1 j = v 2 j + v 3 j; linarith only [hv j])
      | right; left; ext j; exact (by change v 0 j + v 2 j = v 1 j + v 3 j; linarith only [hv j])
      | right; right; ext j; exact (by change v 0 j + v 3 j = v 1 j + v 2 j; linarith only [hv j])
  have hrange : Set.range v = {v 0,v 1,v 2,v 3} := by
    ext y; constructor
    · rintro ⟨j,rfl⟩; fin_cases j <;> simp
    · rintro (rfl|rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  rcases hop with h|h|h
  · refine ⟨![v 0,v 2,v 1,v 3], ?_, h, htri 0 2 3 (by decide) (by decide) (by decide)⟩
    rw [hboundary,hrange]; ext; simp [Matrix.range_cons]; tauto
  · refine ⟨v, hboundary, h, htri 0 1 3 (by decide) (by decide) (by decide)⟩
  · refine ⟨![v 0,v 1,v 3,v 2], ?_, h, htri 0 1 2 (by decide) (by decide) (by decide)⟩
    rw [hboundary,hrange]; ext; simp [Matrix.range_cons]; tauto
