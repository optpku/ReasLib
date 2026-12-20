/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.InnerProductSpace.HalfspaceProjection
public import ReasLib.Optimization.Constraints.FeasibleSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

/-!
# Row halfspaces and polyhedral projection

Each row of the system `A *ᵥ x ≤ b` defines a closed convex halfspace with the row as its
normal. For a nonzero normal, the projection onto that halfspace subtracts a correction
in the normal direction, with coefficient given by the positive part of the row
violation divided by the squared norm of the normal.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open WithLp (toLp)
open scoped RealInnerProductSpace

noncomputable section

section

variable {n p : ℕ}



/-- The `i`th row of `A`, viewed as the halfspace normal `a_i ∈ ℝ^n`. -/
def polyhedral_projection_halfspace_normal
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun j ↦ A i j)

/-- Evaluating the row-normal vector at coordinate `j` gives the matrix entry `A i j`. -/
@[simp] theorem polyhedral_projection_halfspace_normal_apply
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    polyhedral_projection_halfspace_normal A i j = A i j :=
  rfl

/-- Pairing the `i`th row normal with `x` recovers the `i`th coordinate of `A x`. -/
@[simp] theorem polyhedral_projection_halfspace_normal_inner
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (polyhedral_projection_halfspace_normal A i) x = A.toEuclideanLin x i := by
  calc
    inner ℝ (polyhedral_projection_halfspace_normal A i) x =
        x.ofLp ⬝ᵥ fun j ↦ A i j := by
          simpa [polyhedral_projection_halfspace_normal] using
            EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) x.ofLp
    _ = (fun j ↦ A i j) ⬝ᵥ x.ofLp := by
      rw [dotProduct_comm]
    _ = A.mulVec x.ofLp i := by
      simp [Matrix.mulVec]
    _ = (A.toEuclideanLin x).ofLp i := by
      rfl
    _ = A.toEuclideanLin x i := by
      rfl

/-- The `i`th row halfspace
`C_i = {x ∈ ℝ^n | ⟪a_i, x⟫ ≤ b_i}` associated to `A x ≤ b`. -/
def polyhedral_projection_halfspace
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  halfSpace (polyhedral_projection_halfspace_normal A i) (b i)

/-- Membership in the `i`th row halfspace is exactly the `i`th scalar inequality of `A x ≤ b`. -/
@[simp] theorem mem_polyhedral_projection_halfspace_iff
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ polyhedral_projection_halfspace A b i ↔ A.toEuclideanLin x i ≤ b i := by
  simp [polyhedral_projection_halfspace, mem_halfSpace_iff]

/-- Each row halfspace of `A x ≤ b` is closed. -/
theorem polyhedral_projection_halfspace_isClosed
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    IsClosed (polyhedral_projection_halfspace A b i) := by
  have heq : polyhedral_projection_halfspace A b i =
      (innerSL ℝ (polyhedral_projection_halfspace_normal A i)) ⁻¹' Set.Iic (b i) := by
    ext x
    simp [polyhedral_projection_halfspace, mem_halfSpace_iff]
  rw [heq]
  exact isClosed_Iic.preimage (innerSL ℝ (polyhedral_projection_halfspace_normal A i)).continuous

/-- Each row halfspace of `A x ≤ b` is convex. -/
theorem polyhedral_projection_halfspace_convex
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    Convex ℝ (polyhedral_projection_halfspace A b i) := by
  simpa [polyhedral_projection_halfspace] using
    convex_halfSpace_owner (polyhedral_projection_halfspace_normal A i) (b i)

/-- A nonempty feasible set `A x ≤ b` gives nonemptiness of every row halfspace. -/
theorem polyhedral_projection_halfspace_nonempty_of_feasible_set_nonempty
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hS_nonempty : (polyhedral_projection_feasible_set A b).Nonempty) (i : Fin p) :
    (polyhedral_projection_halfspace A b i).Nonempty := by
  rcases hS_nonempty with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  exact (mem_polyhedral_projection_halfspace_iff A b i x).2
    ((mem_polyhedral_projection_feasible_set A b).1 hx i)

/-- A row halfspace with nonzero normal is automatically nonempty. -/
theorem polyhedral_projection_halfspace_nonempty_of_normal_ne_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (i : Fin p) (ha : polyhedral_projection_halfspace_normal A i ≠ 0) :
    (polyhedral_projection_halfspace A b i).Nonempty := by
  refine ⟨((b i) / ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ)) •
      polyhedral_projection_halfspace_normal A i, ?_⟩
  rw [polyhedral_projection_halfspace, mem_halfSpace_iff, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hnorm : ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have hboundary :
      ((b i) / ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ)) *
          ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ) =
        b i := by
    field_simp [hnorm]
  exact hboundary.le

/-- Under a nonzero row normal, projecting onto the `i`th row halfspace has the standard
halfspace projection formula. -/
theorem polyhedral_projection_halfspace_projectionPoint_eq
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n))
    (ha : polyhedral_projection_halfspace_normal A i ≠ 0) :
    (projectionPoint (polyhedral_projection_halfspace A b i)
      (polyhedral_projection_halfspace_nonempty_of_normal_ne_zero A b i ha)
      (polyhedral_projection_halfspace_isClosed A b i)
      (polyhedral_projection_halfspace_convex A b i) x) =
      x - (((inner ℝ (polyhedral_projection_halfspace_normal A i) x - b i)⁺ /
        ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ)) •
        polyhedral_projection_halfspace_normal A i) := by
  let C := polyhedral_projection_halfspace A b i
  let hCi_nonempty : C.Nonempty :=
    polyhedral_projection_halfspace_nonempty_of_normal_ne_zero A b i ha
  let z :=
    x - (((inner ℝ (polyhedral_projection_halfspace_normal A i) x - b i)⁺ /
      ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ)) •
      polyhedral_projection_halfspace_normal A i)
  let hCi_closed : IsClosed C := by
    dsimp [C]
    exact polyhedral_projection_halfspace_isClosed A b i
  let hCi_convex : Convex ℝ C := by
    dsimp [C]
    exact polyhedral_projection_halfspace_convex A b i
  have hP :
      P[C] x = {z} := by
    simpa [C, z, polyhedral_projection_halfspace] using
      projection_mapping_halfSpace_eq_singleton_positivePartCorrection
        (polyhedral_projection_halfspace_normal A i) x (b i) ha
  have hPi :
      projectionPoint C hCi_nonempty hCi_closed hCi_convex x ∈ P[C] x := by
    rw [mem_projection_mapping_iff, isMinOn_iff]
    refine ⟨?_, ?_⟩
    · exact projectionPoint_mem C hCi_nonempty
        (hCi_closed)
        (hCi_convex) x
    · intro y hy
      have h_bdd : BddBelow (Set.range fun w : C ↦ ‖x - w‖) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact norm_nonneg (x - (w : EuclideanSpace ℝ (Fin n)))
      have hinf :
          (⨅ w : C, ‖x - w‖) ≤ ‖x - y‖ := by
        simpa using ciInf_le h_bdd ⟨y, hy⟩
      have hproj :
          ‖x -
              projectionPoint C hCi_nonempty hCi_closed hCi_convex x‖ =
            ⨅ w : C, ‖x - w‖ := by
        simpa [norm_sub_rev] using
          norm_sub_metricProjection_eq_iInf C hCi_nonempty
            (hCi_closed)
            (hCi_convex) x
      simpa [norm_sub_rev] using le_trans hproj.le hinf
  have hz :
      projectionPoint C hCi_nonempty hCi_closed hCi_convex x ∈
        ({z} : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [hP] using hPi
  simpa [C, hCi_nonempty, z] using Set.mem_singleton_iff.mp hz

end
