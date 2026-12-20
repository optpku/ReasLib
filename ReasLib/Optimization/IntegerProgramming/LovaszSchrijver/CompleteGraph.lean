/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CompleteGraphPacking
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.SingletonMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver relaxations of the five-vertex complete graph

Starting from the edge relaxation of the stable-set polytope of the
complete graph on five vertices, both the linear Lovász–Schrijver step
and the full coordinate lift-and-project closure impose the triangle
inequalities. The semidefinite Lovász–Schrijver step gives the clique
relaxation, where the sum of all five coordinates is at most one.

The proofs use a moment matrix with zero off-diagonal entries in
its vertex block and characterize when it is positive semidefinite.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.6.
-/

open scoped BigOperators Matrix LovaszSchrijverNotation

@[expose] public section

namespace LovaszSchrijver.CompleteGraph

open ReasLib.Optimization.IntegerProgramming

/-- The coordinate lift-and-project hull at `i` of the five-vertex complete-graph edge relaxation
satisfies `x i + x j + x k ≤ 1` whenever `i`, `j`, and `k` are distinct. -/
lemma coordinateHull_triple_bound
    {x : Fin 5 → ℝ}
    {i j k : Fin 5}
    (hx : x ∈ coordinate_lift_project_hull Q(SimpleGraph.completeGraph (Fin 5)) i)
    (hij : i ≠ j)
    (hik : i ≠ k)
    (hjk : j ≠ k) :
    x i + x j + x k ≤ 1 := by
  have hconv :
      Convex ℝ {y : Fin 5 → ℝ | y i + y j + y k ≤ 1} := by
    intro y hy z hz a b ha hb hab
    dsimp
    have hy' : y i + y j + y k ≤ 1 := hy
    have hz' : z i + z j + z k ≤ 1 := hz
    nlinarith
  rw [coordinate_lift_project_hull_def] at hx
  have hxHalfspace :
      x ∈ {y : Fin 5 → ℝ | y i + y j + y k ≤ 1} := by
    refine (convexHull_min ?_ hconv) hx
    intro y hy
    rcases hy with ⟨hyQ, hyi⟩ | ⟨hyQ, hyi⟩
    · rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hyQ
      have hyi' : y i = 0 := hyi
      have hpair : y j + y k ≤ 1 := hyQ.2 hjk
      simpa [hyi', add_assoc, add_comm, add_left_comm] using hpair
    · rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hyQ
      have hyi' : y i = 1 := hyi
      have hyj_zero : y j = 0 := by
        have hpair : y i + y j ≤ 1 := hyQ.2 hij
        linarith [hyQ.1 j, hyi']
      have hyk_zero : y k = 0 := by
        have hpair : y i + y k ≤ 1 := hyQ.2 hik
        linarith [hyQ.1 k, hyi']
      simp [hyi', hyj_zero, hyk_zero]
  exact hxHalfspace

/-- The normalized residual point at coordinate `i` is zero at `i` and has entries
`x j / (1 - x i)` at every other coordinate `j`. -/
noncomputable def normalizedResidualPoint (x : Fin 5 → ℝ) (i : Fin 5) : Fin 5 → ℝ :=
  fun j ↦ if j = i then 0 else x j / (1 - x i)

/-- A vector in the homogenized cone of the five-vertex complete-graph edge relaxation has
nonnegative height and data coordinates. The sum on each distinct pair is at most its height. -/
lemma homogenizedCone_edge_relaxation_bounds
    {y : Fin 6 → ℝ}
    (hy : y ∈ homogenized_cone (Q(SimpleGraph.completeGraph (Fin 5)))) :
    0 ≤ y 0 ∧
      (∀ i : Fin 5, 0 ≤ y i.succ) ∧
      ∀ ⦃i j : Fin 5⦄, i ≠ j → y i.succ + y j.succ ≤ y 0 := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  have hxQ : x ∈ Q(SimpleGraph.completeGraph (Fin 5)) := by
    rwa [convexHull_eq_self.2 CompleteGraphPacking.convex_edge_relaxation] at hxHull
  rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hxQ
  refine ⟨?_, ?_, ?_⟩
  · -- The top coordinate is exactly the cone scalar.
    simpa [homogenized_point] using ht
  · -- The lower coordinates inherit nonnegativity from the dehomogenized feasible point.
    intro i
    simpa [homogenized_point] using mul_nonneg ht (hxQ.1 i)
  · intro i j hij
    -- Multiply the pairwise inequality by the nonnegative cone height.
    have hscaled : t * (x i + x j) ≤ t := by
      simpa using mul_le_mul_of_nonneg_left (hxQ.2 hij) ht
    calc
      (t • homogenized_point x) i.succ + (t • homogenized_point x) j.succ
          = t * x i + t * x j := by
              simp [homogenized_point]
      _ = t * (x i + x j) := by
            ring
      _ ≤ t := hscaled
      _ = (t • homogenized_point x) 0 := by
            simp [homogenized_point]

/-- A Lovász–Schrijver matrix for the five-vertex complete-graph edge relaxation with first
column `homogenized_point x` has zero off-diagonal entries in its lower block. -/
lemma witness_offDiag_eq_zero
    {x : Fin 5 → ℝ}
    {Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hY : IsLovaszSchrijverMatrix (Q(SimpleGraph.completeGraph (Fin 5))) Y)
    (hcol0 : Y.mulVec (Pi.single (0 : Fin 6) 1) = homogenized_point x) :
    ∀ ⦃i j : Fin 5⦄, i ≠ j → Y i.succ j.succ = 0 := by
  rcases (isLovaszSchrijverMatrix_iff _ Y).1 hY with ⟨hSymm, -, hrest, hdiag⟩
  have hYi0 : ∀ i : Fin 5, Y i.succ 0 = x i := by
    intro i
    simpa [Matrix.mulVec_single_one, Matrix.col, homogenized_point] using congr_fun hcol0 i.succ
  have hY0i : ∀ i : Fin 5, Y 0 i.succ = x i := by
    intro i
    calc
      Y 0 i.succ = Y i.succ 0 := by
        simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hSymm 0) i.succ).symm
      _ = x i := hYi0 i
  have hYii : ∀ i : Fin 5, Y i.succ i.succ = x i := by
    intro i
    rw [hdiag i, hYi0 i]
  intro i j hij
  have hji : j ≠ i := fun h ↦ hij h.symm
  have hconeCol :
      Y.mulVec (Pi.single i.succ 1) ∈ homogenized_cone (Q(SimpleGraph.completeGraph (Fin 5))) :=
    (hrest i).1
  have hbounds := homogenizedCone_edge_relaxation_bounds hconeCol
  have hnonneg : 0 ≤ Y j.succ i.succ := by
    simpa [Matrix.mulVec_single_one, Matrix.col] using hbounds.2.1 j
  have hpair :
      Y i.succ i.succ + Y j.succ i.succ ≤ Y 0 i.succ := by
    have hpair' : Y j.succ i.succ + Y i.succ i.succ ≤ Y 0 i.succ := by
      simpa [Matrix.mulVec_single_one, Matrix.col] using hbounds.2.2 hji
    linarith
  have hji_zero : Y j.succ i.succ = 0 := by
    linarith [hpair, hYii i, hY0i i, hnonneg]
  calc
    Y i.succ j.succ = Y j.succ i.succ := by
      simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hSymm i.succ) j.succ).symm
    _ = 0 := hji_zero

/-- For a triangle-feasible point `x` with `1 - x i > 0`, the normalized residual point at `i`
belongs to the five-vertex complete-graph edge relaxation. -/
lemma normalizedResidualPoint_mem_edge_relaxation
    {x : Fin 5 → ℝ}
    (hx : x ∈ CompleteGraphPacking.triangleRelaxation)
    (i : Fin 5)
    (hpos : 0 < 1 - x i) :
    normalizedResidualPoint x i ∈ Q(SimpleGraph.completeGraph (Fin 5)) := by
  rw [CompleteGraphPacking.mem_triangleRelaxation_iff] at hx
  have hxQ : x ∈ Q(SimpleGraph.completeGraph (Fin 5)) :=
    CompleteGraphPacking.triangleRelaxation_subset_edge_relaxation
      ((CompleteGraphPacking.mem_triangleRelaxation_iff x).2 hx)
  rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hxQ ⊢
  refine ⟨?_, ?_⟩
  · -- Each residual coordinate is either zero or a nonnegative rescaling of a feasible coordinate.
    intro j
    by_cases hji : j = i
    · subst hji
      simp [normalizedResidualPoint]
    · simp [normalizedResidualPoint, hji, div_nonneg, hx.1 j, le_of_lt hpos]
  · intro j k hjk
    by_cases hji : j = i
    · have hpair : x i + x k ≤ 1 := by
        simpa [hji] using hxQ.2 hjk
      have hki : k ≠ i := by
        intro hki
        exact hjk (hji.trans hki.symm)
      have hbound : x k ≤ 1 - x i := by
        linarith
      have hdiv : x k / (1 - x i) ≤ 1 := by
        exact (div_le_iff₀ hpos).2 (by simpa [one_mul] using hbound)
      have : 0 + x k / (1 - x i) ≤ 1 := by
        simpa using hdiv
      simpa [normalizedResidualPoint, hji, hki] using this
    by_cases hki : k = i
    · have hpair : x i + x j ≤ 1 := by
        simpa [hki, add_comm] using hxQ.2 (fun h ↦ hjk h.symm)
      have hbound : x j ≤ 1 - x i := by
        linarith
      have hdiv : x j / (1 - x i) ≤ 1 := by
        exact (div_le_iff₀ hpos).2 (by simpa [one_mul] using hbound)
      have : x j / (1 - x i) + 0 ≤ 1 := by
        simpa using hdiv
      simpa [normalizedResidualPoint, hji, hki] using this
    have hij : i ≠ j := fun h ↦ hji h.symm
    have hik : i ≠ k := fun h ↦ hki h.symm
    have htriple : x i + x j + x k ≤ 1 := hx.2 hij hik hjk
    have hsum_le : x j + x k ≤ 1 - x i := by
      linarith
    have hdiv : (x j + x k) / (1 - x i) ≤ 1 := by
      exact (div_le_iff₀ hpos).2 (by simpa [one_mul] using hsum_le)
    have hrewrite :
        x j / (1 - x i) + x k / (1 - x i) = (x j + x k) / (1 - x i) := by
      ring
    simpa [normalizedResidualPoint, hji, hki, hrewrite] using hdiv

/-- For a triangle-feasible point `x` in five dimensions, the singleton moment matrix is
Lovász–Schrijver admissible for the complete-graph edge relaxation and has first column `(1, x)`. -/
lemma singletonMomentMatrix_isLovaszSchrijverMatrix
    {x : Fin 5 → ℝ}
    (hx : x ∈ CompleteGraphPacking.triangleRelaxation) :
    IsLovaszSchrijverMatrix (Q(SimpleGraph.completeGraph (Fin 5))) (singletonMomentMatrix x) ∧
      (singletonMomentMatrix x).mulVec (Pi.single (0 : Fin 6) 1) = homogenized_point x := by
  rw [CompleteGraphPacking.mem_triangleRelaxation_iff] at hx
  have hxTriple : x ∈ CompleteGraphPacking.triangleRelaxation :=
    (CompleteGraphPacking.mem_triangleRelaxation_iff x).2 hx
  have hQ : x ∈ Q(SimpleGraph.completeGraph (Fin 5)) :=
    CompleteGraphPacking.triangleRelaxation_subset_edge_relaxation hxTriple
  have hIndicatorQ :
      ∀ i : Fin 5, (Pi.single i (1 : ℝ) : Fin 5 → ℝ) ∈ Q(SimpleGraph.completeGraph (Fin 5)) := by
    intro i
    rw [CompleteGraphPacking.mem_edge_relaxation_iff]
    constructor
    · intro j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    · intro j k hjk
      by_cases hji : j = i
      · subst j
        by_cases hki : k = i
        · exact False.elim (hjk hki.symm)
        · simp [hki]
      · by_cases hki : k = i
        · subst k
          simp [hji]
        · simp [hji, hki]
  have hzeroQ : (0 : Fin 5 → ℝ) ∈ Q(SimpleGraph.completeGraph (Fin 5)) := by
    rw [CompleteGraphPacking.mem_edge_relaxation_iff]
    constructor <;> simp
  have hcol0 :
      (singletonMomentMatrix x).mulVec (Pi.single (0 : Fin 6) 1) = homogenized_point x :=
    singletonMomentMatrix_mulVec_single_zero x
  refine ⟨?_, hcol0⟩
  rw [isLovaszSchrijverMatrix_iff]
  refine ⟨singletonMomentMatrix_transpose x, ?_, ?_, ?_⟩
  · -- The first column is the homogenized point of `x`, and `x` belongs to the edge relaxation.
    rw [hcol0]
    exact homogenized_point_mem_homogenized_cone _ (subset_convexHull ℝ _ hQ)
  · intro i
    refine ⟨?_, ?_⟩
    · -- The `i`th lifted column is `x i` times the homogenized unit vector at `i`.
      rw [mem_homogenized_cone_iff]
      refine ⟨x i, hx.1 i, Pi.single i (1 : ℝ), subset_convexHull ℝ _ (hIndicatorQ i), ?_⟩
      exact singletonMomentMatrix_mulVec_single_succ x i
    · by_cases hzero : 1 - x i = 0
      · -- When the residual height vanishes, pairwise feasibility of `x` forces the residual
        -- column itself to be zero.
        rw [mem_homogenized_cone_iff]
        refine ⟨0, le_rfl, 0, subset_convexHull ℝ (Q(SimpleGraph.completeGraph (Fin 5))) hzeroQ, ?_⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · have hxi_one : x i = 1 := by
            linarith
          simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix, hxi_one]
        · intro j
          by_cases hji : j = i
          · subst hji
            simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix]
          · have hpair : x i + x j ≤ 1 :=
              ((CompleteGraphPacking.mem_edge_relaxation_iff x).1 hQ).2 (fun hij ↦ hji hij.symm)
            have hxj_zero : x j = 0 := by
              have hxi_one : x i = 1 := by
                linarith
              linarith [hx.1 j, hpair, hxi_one]
            simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix,
              hxj_zero]
      · have hnonneg : 0 ≤ 1 - x i := by
          have hbox := CompleteGraphPacking.edge_relaxation_subset_unitBox hQ
          have hxi : x i ≤ 1 := by
            simpa using ((mem_prefix_unit_box_iff (Nat.le_refl 5) x).1 hbox i).2
          exact sub_nonneg.mpr hxi
        have hne : 0 ≠ 1 - x i := by
          simpa [eq_comm] using hzero
        have hpos : 0 < 1 - x i := lt_of_le_of_ne hnonneg hne
        have hresQ :
            normalizedResidualPoint x i ∈ Q(SimpleGraph.completeGraph (Fin 5)) :=
          normalizedResidualPoint_mem_edge_relaxation
            hxTriple i hpos
        rw [mem_homogenized_cone_iff]
        refine ⟨1 - x i, le_of_lt hpos, normalizedResidualPoint x i,
          subset_convexHull ℝ (Q(SimpleGraph.completeGraph (Fin 5))) hresQ, ?_⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · -- The residual top coordinate is the expected slack `1 - x i`.
          simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix,
            homogenized_point]
        · intro j
          by_cases hji : j = i
          · subst hji
            simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix,
              normalizedResidualPoint, homogenized_point]
          · have hden : (1 - x i) ≠ 0 := ne_of_gt hpos
            calc
              ((singletonMomentMatrix x).mulVec
                  (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) j.succ
                  = x j := by
                      simp [Matrix.mulVec_sub, Matrix.col, singletonMomentMatrix,
                        hji]
              _ = (1 - x i) * (x j / (1 - x i)) := by
                    symm
                    field_simp [hden]
              _ = ((1 - x i) • homogenized_point (normalizedResidualPoint x i)) j.succ := by
                    simp [normalizedResidualPoint, homogenized_point, hji]
  · exact singletonMomentMatrix_diag_eq_firstColumn x

/-- The singleton moment matrix of a point in the five-vertex complete-graph clique
relaxation is positive semidefinite. -/
lemma singletonMomentMatrix_posSemidef_of_mem_clique
    {x : Fin 5 → ℝ}
    (hx : x ∈ K(SimpleGraph.completeGraph (Fin 5))) :
    (singletonMomentMatrix x).PosSemidef := by
  rw [CompleteGraphPacking.mem_clique_relaxation_iff] at hx
  exact singletonMomentMatrix_posSemidef hx.1 hx.2

/-- The linear Lovász–Schrijver relaxation of the five-vertex complete-graph edge relaxation
satisfies all triangle-clique inequalities. -/
lemma mem_triangleRelaxation_of_mem_N
    {x : Fin 5 → ℝ}
    (hxN : x ∈ N(Q(SimpleGraph.completeGraph (Fin 5)))) :
    x ∈ CompleteGraphPacking.triangleRelaxation := by
  rw [mem_lovasz_schrijver_N_iff] at hxN
  rcases hxN with ⟨Y, hY, hcol0⟩
  have hxQ : x ∈ Q(SimpleGraph.completeGraph (Fin 5)) := by
    exact lovasz_schrijver_N_subset _ CompleteGraphPacking.convex_edge_relaxation
      ((mem_lovasz_schrijver_N_iff _ x).2 ⟨Y, hY, hcol0⟩)
  rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hxQ
  rw [CompleteGraphPacking.mem_triangleRelaxation_iff]
  rcases (isLovaszSchrijverMatrix_iff _ Y).1 hY with ⟨hSymm, -, hrest, hdiag⟩
  have hoffDiag := witness_offDiag_eq_zero hY hcol0
  have hY00 : Y 0 0 = 1 := by
    simpa [Matrix.mulVec_single_one, Matrix.col, homogenized_point] using congr_fun hcol0 0
  have hYi0 : ∀ i : Fin 5, Y i.succ 0 = x i := by
    intro i
    simpa [Matrix.mulVec_single_one, Matrix.col, homogenized_point] using congr_fun hcol0 i.succ
  have hY0i : ∀ i : Fin 5, Y 0 i.succ = x i := by
    intro i
    calc
      Y 0 i.succ = Y i.succ 0 := by
        simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hSymm 0) i.succ).symm
      _ = x i := hYi0 i
  refine ⟨hxQ.1, ?_⟩
  intro i j k hij hik hjk
  have hji : j ≠ i := fun h ↦ hij h.symm
  have hki : k ≠ i := fun h ↦ hik h.symm
  have hresidual :
      Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1) ∈
        homogenized_cone (Q(SimpleGraph.completeGraph (Fin 5))) :=
    (hrest i).2
  have hbounds := homogenizedCone_edge_relaxation_bounds hresidual
  have htop :
      (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) 0 = 1 - x i := by
    simp [Matrix.mulVec_sub, Matrix.col, hY00, hY0i i]
  have hjcoord :
      (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) j.succ = x j := by
    have hzero : Y j.succ i.succ = 0 := hoffDiag hji
    simp [Matrix.mulVec_sub, Matrix.col, hYi0 j, hzero]
  have hkcoord :
      (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) k.succ = x k := by
    have hzero : Y k.succ i.succ = 0 := hoffDiag hki
    simp [Matrix.mulVec_sub, Matrix.col, hYi0 k, hzero]
  have hpair :
      (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) j.succ +
        (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) k.succ ≤
          (Y.mulVec (Pi.single (0 : Fin 6) 1 - Pi.single i.succ 1)) 0 := by
    exact hbounds.2.2 hjk
  rw [hjcoord, hkcoord, htop] at hpair
  linarith

/-- The semidefinite Lovász–Schrijver relaxation of the five-vertex complete-graph edge
relaxation equals the clique relaxation, given by nonnegativity and total sum at most one. -/
theorem N_plus_eq_clique_relaxation :
    N₊(Q(SimpleGraph.completeGraph (Fin 5))) = K(SimpleGraph.completeGraph (Fin 5)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxN : x ∈ N(Q(SimpleGraph.completeGraph (Fin 5))) :=
      lovasz_schrijver_N_plus_subset_N _ hx
    have hxTriple : x ∈ CompleteGraphPacking.triangleRelaxation :=
      mem_triangleRelaxation_of_mem_N hxN
    rw [CompleteGraphPacking.mem_triangleRelaxation_iff] at hxTriple
    rw [mem_lovasz_schrijver_N_plus_iff] at hx
    rcases hx with ⟨Y, hY, hYpsd, hcol0⟩
    rcases (isLovaszSchrijverMatrix_iff _ Y).1 hY with ⟨hSymm, _, _, hdiag⟩
    have hoffDiag := witness_offDiag_eq_zero hY hcol0
    have hY00 : Y 0 0 = 1 := by
      simpa [Matrix.mulVec_single_one, Matrix.col, homogenized_point] using congr_fun hcol0 0
    have hYi0 : ∀ i : Fin 5, Y i.succ 0 = x i := by
      intro i
      simpa [Matrix.mulVec_single_one, Matrix.col, homogenized_point] using congr_fun hcol0 i.succ
    have hY0i : ∀ i : Fin 5, Y 0 i.succ = x i := by
      intro i
      calc
        Y 0 i.succ = Y i.succ 0 := by
          simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hSymm 0) i.succ).symm
        _ = x i := hYi0 i
    have hYii : ∀ i : Fin 5, Y i.succ i.succ = x i := by
      intro i
      rw [hdiag i, hYi0 i]
    let v : Fin 6 → ℝ := Fin.cons 1 (fun _ : Fin 5 ↦ (-1 : ℝ))
    have hv_nonneg : 0 ≤ dotProduct v (Y.mulVec v) := by
      simpa using hYpsd.dotProduct_mulVec_nonneg v
    have hmul_top : (Y.mulVec v) 0 = 1 - ∑ i : Fin 5, x i := by
      -- The top coordinate sees only the first row of the witness.
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp [v, hY00, hY0i]
      ring
    have hmul_succ : ∀ i : Fin 5, (Y.mulVec v) i.succ = 0 := by
      intro i
      -- Each lower coordinate cancels its diagonal term, and the off-diagonal terms vanish.
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow_sum :
          ∑ j : Fin 5, Y i.succ j.succ * (-1 : ℝ) = -Y i.succ i.succ := by
        rw [Finset.sum_eq_single i]
        · ring
        · intro j _ hji
          have hzero : Y i.succ j.succ = 0 := hoffDiag (fun h ↦ hji h.symm)
          simp [hzero]
        · intro hi
          exfalso
          exact hi (by simp)
      calc
        Y i.succ 0 * v 0 + ∑ j : Fin 5, Y i.succ j.succ * v j.succ
            = Y i.succ 0 + ∑ j : Fin 5, Y i.succ j.succ * (-1 : ℝ) := by
                simp [v]
        _ = Y i.succ 0 - Y i.succ i.succ := by
              rw [hrow_sum]
              ring
        _ = 0 := by
              rw [hYi0 i, hYii i]
              ring
    rw [CompleteGraphPacking.mem_clique_relaxation_iff]
    refine ⟨hxTriple.1, ?_⟩
    have hquad : dotProduct v (Y.mulVec v) = 1 - ∑ i : Fin 5, x i := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp [v, hmul_top, hmul_succ]
    rw [hquad] at hv_nonneg
    linarith
  · intro x hx
    have hxTriple : x ∈ CompleteGraphPacking.triangleRelaxation :=
      CompleteGraphPacking.clique_relaxation_subset_triangleRelaxation hx
    obtain ⟨hY, hcol0⟩ := singletonMomentMatrix_isLovaszSchrijverMatrix hxTriple
    rw [mem_lovasz_schrijver_N_plus_iff]
    refine ⟨singletonMomentMatrix x, hY, ?_, hcol0⟩
    exact singletonMomentMatrix_posSemidef_of_mem_clique hx

/-- The linear Lovász–Schrijver relaxation of the five-vertex complete-graph edge relaxation
equals the nonnegative relaxation with unit-sum bounds on all distinct triples. -/
theorem N_eq_triangleRelaxation :
    N(Q(SimpleGraph.completeGraph (Fin 5))) = CompleteGraphPacking.triangleRelaxation := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_triangleRelaxation_of_mem_N hx
  · intro x hx
    obtain ⟨hY, hcol0⟩ := singletonMomentMatrix_isLovaszSchrijverMatrix hx
    rw [mem_lovasz_schrijver_N_iff]
    exact ⟨singletonMomentMatrix x, hY, hcol0⟩

/-- The lift-and-project closure of the five-vertex complete-graph edge relaxation over all
coordinates equals the triangle relaxation. -/
theorem coordinateClosure_eq_triangleRelaxation :
    lift_project_closure Q(SimpleGraph.completeGraph (Fin 5)) Finset.univ =
      CompleteGraphPacking.triangleRelaxation := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_lift_project_closure_iff] at hx
    have hxQ : x ∈ Q(SimpleGraph.completeGraph (Fin 5)) :=
      coordinate_lift_project_hull_subset_of_convex _ CompleteGraphPacking.convex_edge_relaxation 0
        (hx 0 (by simp))
    rw [CompleteGraphPacking.mem_edge_relaxation_iff] at hxQ
    rw [CompleteGraphPacking.mem_triangleRelaxation_iff]
    refine ⟨hxQ.1, ?_⟩
    intro i j k hij hik hjk
    exact coordinateHull_triple_bound
      (hx i (by simp)) hij hik hjk
  · intro x hx
    have hxN : x ∈ N(Q(SimpleGraph.completeGraph (Fin 5))) := by
      rw [N_eq_triangleRelaxation]
      exact hx
    rw [mem_lift_project_closure_iff]
    intro j hj
    exact lovasz_schrijver_N_subset_coordinate_lift_project_hull
      _ CompleteGraphPacking.edge_relaxation_subset_unitBox j hxN

end LovaszSchrijver.CompleteGraph
