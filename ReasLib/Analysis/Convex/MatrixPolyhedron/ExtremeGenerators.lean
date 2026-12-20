/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolyhedralExtremeRay
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Homogenization
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extreme generators of pointed polyhedra

Homogenization takes a nonempty pointed polyhedron to a pointed polyhedral cone.
Its positive-height extreme rays normalize to vertices of the original polyhedron,
and its zero-height extreme rays project to extreme rays of the recession cone.
Every point of a pointed polyhedron is therefore the sum of a convex combination
of vertices and a conic combination of extreme ray generators.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 3.12 and 3.14.
-/

public section

open scoped Matrix Pointwise

variable {n : ℕ}

/-- Homogenizing a nonempty pointed polyhedron produces a pointed
polyhedral cone. -/
lemma homogenizedPolyhedronCone_pointed_of_pointed
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (hP_pointed : is_pointed ℝ (primal_feasible_region A b)) :
    is_pointed ℝ (primal_feasible_region (homogenized_polyhedron_matrix A b) 0) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro g hg
  rw [mem_linealitySpace_iff] at hg
  have hzero_mem :
      (0 : Fin (n + 1) → ℝ) ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
    intro i
    simp [Matrix.mulVec]
  have hg_mem : g ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
    simpa using hg hzero_mem 1
  have hneg_mem : -g ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
    simpa using hg hzero_mem (-1)
  have hg_data :=
    (mem_homogenized_polyhedron_cone_iff_general A b (Fin.init g) (g (Fin.last n))).mp
      (by simpa [primal_feasible_region] using hg_mem)
  have hneg_data :=
    (mem_homogenized_polyhedron_cone_iff_general A b (-(Fin.init g)) (-(g (Fin.last n)))).mp
      (by
        have heq : Fin.snoc (-(Fin.init g)) (-(g (Fin.last n))) = -g := by
          ext i
          cases i using Fin.lastCases with
          | last => simp
          | cast i => simp [Fin.init]
        rw [heq]
        exact hneg_mem)
  have hheight_zero : g (Fin.last n) = 0 := by
    linarith [hg_data.2, hneg_data.2]
  have hrec : recessionCone ℝ (primal_feasible_region A b) = {r | A.mulVec r ≤ 0} :=
    polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty
  have hvisible_rec : Fin.init g ∈ recessionCone ℝ (primal_feasible_region A b) := by
    rw [hrec]
    intro i
    simpa [hheight_zero] using hg_data.1 i
  have hvisible_neg_rec : -(Fin.init g) ∈ recessionCone ℝ (primal_feasible_region A b) := by
    rw [hrec]
    intro i
    simpa [hheight_zero] using hneg_data.1 i
  have hvisible_lineality : Fin.init g ∈ linealitySpace ℝ (primal_feasible_region A b) := by
    rw [linealitySpace_eq_recessionCone_inter_neg]
    exact ⟨hvisible_rec, by rwa [mem_neg_recessionCone_iff]⟩
  have hvisible_zero : Fin.init g = 0 :=
    (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hP_pointed) _ hvisible_lineality
  -- Both the visible coordinates and the homogenizing height vanish.
  ext i
  cases i using Fin.lastCases with
  | last => simp [hheight_zero]
  | cast i => exact congrFun hvisible_zero i

/-- An extreme ray of the homogenization of a nonempty matrix feasible region either has
positive height and normalizes to an extreme point, or has zero height and projects to an
extreme ray of the recession cone. -/
lemma homogenizedExtremeRay_classification
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    {g : Fin (n + 1) → ℝ}
    (hg_extreme :
      IsExtremeRayOfCone (primal_feasible_region (homogenized_polyhedron_matrix A b) 0) g) :
    (0 < g (Fin.last n) ∧
        (fun i : Fin n ↦ g i.castSucc / g (Fin.last n)) ∈
          (primal_feasible_region A b).extremePoints ℝ) ∨
      (g (Fin.last n) = 0 ∧
        IsExtremeRayOfCone (recessionCone ℝ (primal_feasible_region A b)) (Fin.init g)) := by
  let x : Fin n → ℝ := Fin.init g
  let y : ℝ := g (Fin.last n)
  have hg_ray :
      g ∈ (PointedCone.hull ℝ ({g} : Set (Fin (n + 1) → ℝ)) :
        Set (Fin (n + 1) → ℝ)) :=
    PointedCone.subset_hull (by simp)
  have hg_mem : g ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 :=
    (isExtremeRayOfCone_iff.mp hg_extreme).isExtreme.subset hg_ray
  have hg_data :=
    (mem_homogenized_polyhedron_cone_iff_general A b x y).mp (by
      simpa [x, y] using hg_mem)
  have hrec : recessionCone ℝ (primal_feasible_region A b) = {r | A.mulVec r ≤ 0} :=
    polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty
  rcases lt_or_eq_of_le hg_data.2 with hy_pos | hy_zero
  · left
    refine ⟨hy_pos, ?_⟩
    rw [mem_extremePoints_iff_left]
    constructor
    · intro i
      have hi := hg_data.1 i
      have hscaled := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hy_pos.le)
      have hvisible_scaled :
          (fun j : Fin n ↦ g j.castSucc / g (Fin.last n)) = y⁻¹ • x := by
        ext j
        simp [x, y, Fin.init, div_eq_mul_inv, mul_comm]
      calc
        (Matrix.mulVec A (fun j : Fin n ↦ g j.castSucc / g (Fin.last n))) i =
            y⁻¹ * (Matrix.mulVec A x) i := by
              rw [hvisible_scaled, Matrix.mulVec_smul]
              rfl
        _ ≤ y⁻¹ * (y * b i) := hscaled
        _ = b i := by field_simp
    · intro v₁ hv₁ v₂ hv₂ hv_open
      rcases hv_open with ⟨a, c, ha, hc, hac, hv⟩
      let g₁ : Fin (n + 1) → ℝ := y • Fin.snoc v₁ 1
      let g₂ : Fin (n + 1) → ℝ := y • Fin.snoc v₂ 1
      have hg₁_mem : g₁ ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
        have hmem := (mem_homogenized_polyhedron_cone_iff_general A b (y • v₁) y).2 <| by
          constructor
          · intro i
            have hi := hv₁ i
            simpa [Matrix.mulVec_smul, Pi.smul_apply, mul_comm] using
              mul_le_mul_of_nonneg_left hi hy_pos.le
          · exact hy_pos.le
        have heq : g₁ = Fin.snoc (y • v₁) y := by
          ext i
          cases i using Fin.lastCases with
          | last => simp [g₁]
          | cast i => simp [g₁]
        rw [heq]
        exact hmem
      have hg₂_mem : g₂ ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
        have hmem := (mem_homogenized_polyhedron_cone_iff_general A b (y • v₂) y).2 <| by
          constructor
          · intro i
            have hi := hv₂ i
            simpa [Matrix.mulVec_smul, Pi.smul_apply, mul_comm] using
              mul_le_mul_of_nonneg_left hi hy_pos.le
          · exact hy_pos.le
        have heq : g₂ = Fin.snoc (y • v₂) y := by
          ext i
          cases i using Fin.lastCases with
          | last => simp [g₂]
          | cast i => simp [g₂]
        rw [heq]
        exact hmem
      have hg_eq : g = y • Fin.snoc (fun i : Fin n ↦ g i.castSucc / y) 1 := by
        ext i
        cases i using Fin.lastCases with
        | last => simp [y]
        | cast i =>
            simp only [Pi.smul_apply, Fin.snoc_castSucc]
            change g i.castSucc = y * (g i.castSucc / y)
            field_simp
      have hg_open : g ∈ openSegment ℝ g₁ g₂ := by
        refine ⟨a, c, ha, hc, hac, ?_⟩
        rw [hg_eq]
        ext i
        cases i using Fin.lastCases with
        | last =>
            simp [g₁, g₂]
            rw [← add_mul, hac, one_mul]
        | cast i =>
            have hi := congrArg (fun z ↦ z i) hv
            simp [g₁, g₂, Pi.smul_apply] at hi ⊢
            rw [← hi]
            ring
      have hg₁_ray :
          g₁ ∈ (PointedCone.hull ℝ ({g} : Set (Fin (n + 1) → ℝ)) :
            Set (Fin (n + 1) → ℝ)) :=
        (isExtremeRayOfCone_iff.mp hg_extreme).isExtreme.left_mem_of_mem_openSegment
          hg₁_mem hg₂_mem hg_ray hg_open
      rcases Conic.mem_ray_iff.mp hg₁_ray with ⟨μ, hμ, hμg⟩
      have hμ_one : μ = 1 := by
        have hlast := congrArg (fun z ↦ z (Fin.last n)) hμg
        simp [g₁, y] at hlast
        nlinarith
      have hμg_one : g₁ = g := by simpa [hμ_one] using hμg
      ext i
      have hi := congrArg (fun z ↦ z i.castSucc) hμg_one
      dsimp [g₁] at hi
      simp only [Fin.snoc_castSucc] at hi
      change y * v₁ i = g i.castSucc at hi
      exact (eq_div_iff hy_pos.ne').2 (by simpa [mul_comm] using hi)
  · right
    refine ⟨by simpa [y] using hy_zero.symm, ?_⟩
    have hx_rec : x ∈ recessionCone ℝ (primal_feasible_region A b) := by
      rw [hrec]
      intro i
      simpa [← hy_zero] using hg_data.1 i
    have hg_ne : g ≠ 0 := extremeRay_ne_zero hg_extreme
    have hx_ne : x ≠ 0 := by
      intro hx_zero
      apply hg_ne
      ext i
      cases i using Fin.lastCases with
      | last => simpa [y] using hy_zero.symm
      | cast i => exact congrFun hx_zero i
    rw [isExtremeRayOfCone_iff]
    refine
      { convex := (PointedCone.hull ℝ ({x} : Set (Fin n → ℝ))).convex
        isExtreme := ?_
        finrank_direction_eq_one := singletonRayHullFinrankDirectionEqOneOfNeZero hx_ne }
    refine
      { subset := ?_
        left_mem_of_mem_openSegment := ?_ }
    · intro z hz
      rcases Conic.mem_ray_iff.mp hz with ⟨μ, hμ, rfl⟩
      exact smul_mem_recessionCone hx_rec hμ
    · intro r₁ hr₁ r₂ hr₂ z hz_ray hz_open
      rcases hz_open with ⟨a, c, ha, hc, hac, hz⟩
      let lift : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun r ↦ Fin.snoc r 0
      have hlift₁ : lift r₁ ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
        exact (mem_homogenized_polyhedron_cone_iff_general A b r₁ 0).2 <| by
          rw [hrec] at hr₁
          refine ⟨fun i ↦ ?_, le_rfl⟩
          simpa using hr₁ i
      have hlift₂ : lift r₂ ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 := by
        exact (mem_homogenized_polyhedron_cone_iff_general A b r₂ 0).2 <| by
          rw [hrec] at hr₂
          refine ⟨fun i ↦ ?_, le_rfl⟩
          simpa using hr₂ i
      have hliftz_ray :
          lift z ∈ (PointedCone.hull ℝ ({g} : Set (Fin (n + 1) → ℝ)) :
            Set (Fin (n + 1) → ℝ)) := by
        rcases Conic.mem_ray_iff.mp hz_ray with ⟨μ, hμ, rfl⟩
        apply Conic.mem_ray_iff.mpr
        refine ⟨μ, hμ, ?_⟩
        ext i
        cases i using Fin.lastCases with
        | last =>
            have hheight : g (Fin.last n) = 0 := by simpa [y] using hy_zero.symm
            simp [lift, hheight]
        | cast i => simp [lift, Fin.init]
      have hliftz_open : lift z ∈ openSegment ℝ (lift r₁) (lift r₂) := by
        refine ⟨a, c, ha, hc, hac, ?_⟩
        ext i
        cases i using Fin.lastCases with
        | last => simp [lift]
        | cast i =>
            have hi := congrArg (fun w ↦ w i) hz
            simpa [lift, Pi.smul_apply] using hi
      have hlift₁_ray :=
        (isExtremeRayOfCone_iff.mp hg_extreme).isExtreme.left_mem_of_mem_openSegment
          hlift₁ hlift₂ hliftz_ray hliftz_open
      rcases Conic.mem_ray_iff.mp hlift₁_ray with ⟨μ, hμ, hμg⟩
      apply Conic.mem_ray_iff.mpr
      refine ⟨μ, hμ, ?_⟩
      ext i
      have hi := congrArg (fun w ↦ w i.castSucc) hμg
      simpa [lift, x, Fin.init, Pi.smul_apply] using hi

/-- A nonempty pointed polyhedron is contained in the sum of the convex hull of its extreme
points and the cone generated by the extreme rays of its recession cone. -/
lemma pointedPolyhedron_subset_convexHull_extremePoints_add_cone_extremeRays
    (Q : Set (Fin n → ℝ))
    (hQ_nonempty : Q.Nonempty)
    (hQ_polyhedron : is_polyhedron Q)
    (hQ_pointed : is_pointed ℝ Q) :
    Q ⊆ convexHull ℝ (Q.extremePoints ℝ) +
      Conic.cone ℝ {d : Fin n → ℝ | IsExtremeRayOfCone (recessionCone ℝ Q) d} := by
  rcases is_polyhedron_iff.mp hQ_polyhedron with ⟨m, A, b, rfl⟩
  let C : Set (Fin (n + 1) → ℝ) :=
    primal_feasible_region (homogenized_polyhedron_matrix A b) 0
  have hC_polyhedral : is_polyhedral_cone C := by
    refine (is_polyhedral_cone_iff).2 ?_
    exact ⟨m + 1, homogenized_polyhedron_matrix A b, rfl⟩
  have hC_pointed : is_pointed ℝ C := by
    exact homogenizedPolyhedronCone_pointed_of_pointed A b hQ_nonempty hQ_pointed
  rcases existsExtremeRayGeneratingFamilyOfPointedPolyhedralCone C hC_polyhedral hC_pointed with
    ⟨k, gen, hC_gen, hgen_extreme⟩
  let R : Matrix (Fin (n + 1)) (Fin k) ℝ := fun i j ↦ gen j i
  have hC_matrix : C = (matrix_cone R : Set (Fin (n + 1) → ℝ)) := by
    calc
      C = Conic.finitelyGeneratedCone (R := ℝ) gen := hC_gen
      _ = (matrix_cone R : Set (Fin (n + 1) → ℝ)) :=
        Matrix.coe_columnCone_eq_hull_range gen
  have hgen_mem : ∀ j : Fin k, gen j ∈ C := by
    intro j
    rw [hC_gen]
    exact Conic.subset_cone (Set.range gen) (Set.mem_range_self j)
  have hlast_nonneg : ∀ j : Fin k, 0 ≤ R (Fin.last n) j := by
    intro j
    have hj_data :=
      (mem_homogenized_polyhedron_cone_iff_general A b (Fin.init (gen j))
        (gen j (Fin.last n))).mp (by simpa [C] using hgen_mem j)
    simpa [R] using hj_data.2
  intro z hz
  have hz_lift : Fin.snoc z 1 ∈ C := by
    exact (mem_homogenized_polyhedron_cone_iff A b z).2 hz
  have hz_matrix : Fin.snoc z 1 ∈ (matrix_cone R : Set (Fin (n + 1) → ℝ)) := by
    rw [← hC_matrix]
    exact hz_lift
  have hz_split :=
    (mem_columnCone_slice_one_iff
      R hlast_nonneg).1 hz_matrix
  let J₁ : Type := {j : Fin k // 0 < R (Fin.last n) j}
  let J₀ : Type := {j : Fin k // R (Fin.last n) j = 0}
  let vertices : J₁ → Fin n → ℝ :=
    fun a i ↦ R i.castSucc a.1 / R (Fin.last n) a.1
  let rays : J₀ → Fin n → ℝ := fun a i ↦ R i.castSucc a.1
  have hvertices_extreme : Set.range vertices ⊆ (primal_feasible_region A b).extremePoints ℝ := by
    rintro _ ⟨j, rfl⟩
    rcases homogenizedExtremeRay_classification A b hQ_nonempty (hgen_extreme j.1) with
      hpositive | hzero
    · simpa [vertices, R] using hpositive.2
    · exfalso
      exact (ne_of_gt j.2) (by simpa [R] using hzero.1)
  have hrays_extreme :
      Set.range rays ⊆
        {d : Fin n → ℝ | IsExtremeRayOfCone (recessionCone ℝ (primal_feasible_region A b)) d} := by
    rintro _ ⟨j, rfl⟩
    rcases homogenizedExtremeRay_classification A b hQ_nonempty (hgen_extreme j.1) with
      hpositive | hzero
    · exfalso
      have : (0 : ℝ) < 0 := by simpa [R, j.2] using hpositive.1
      linarith
    · exact hzero.2
  rcases hz_split with ⟨u, hu, v, hv, huv⟩
  refine Set.mem_add.mpr ⟨u, ?_, v, ?_, huv⟩
  · exact (convexHull_mono hvertices_extreme) hu
  · exact
      (Conic.cone_min (hrays_extreme.trans
        (Conic.subset_cone {d : Fin n → ℝ |
          IsExtremeRayOfCone (recessionCone ℝ (primal_feasible_region A b)) d}))) hv

/-- Every point of a pointed polyhedron is the sum of a point in the convex hull of its
vertices and a point in the cone generated by its extreme rays. -/
theorem exists_vertex_part_add_extreme_ray_part_of_mem_polyhedron
    {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP_polyhedron : is_polyhedron P)
    (hP_pointed : is_pointed ℝ P)
    {x : Fin n → ℝ} (hx : x ∈ P) :
    ∃ vertexPart rayPart : Fin n → ℝ,
      vertexPart ∈ convexHull ℝ (P.extremePoints ℝ) ∧
      rayPart ∈ PointedCone.hull ℝ {r | IsExtremeRayOfPolyhedron P r} ∧
      x = vertexPart + rayPart := by
  have hP_nonempty : P.Nonempty := ⟨x, hx⟩
  have hx_decomposition :=
    pointedPolyhedron_subset_convexHull_extremePoints_add_cone_extremeRays
      P hP_nonempty hP_polyhedron hP_pointed hx
  rcases Set.mem_add.mp hx_decomposition with
    ⟨vertexPart, hvertexPart, rayPart, hrayPart, hparts_sum⟩
  exact ⟨vertexPart, rayPart, hvertexPart, hrayPart, hparts_sum.symm⟩
