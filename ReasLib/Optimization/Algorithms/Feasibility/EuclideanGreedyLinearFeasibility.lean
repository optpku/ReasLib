/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjectionConvergence

/-!
# Greedy projection for nonnegative linear feasibility

The constraint family consists of the row hyperplanes and the nonnegative
orthant. Each step projects in the Euclidean norm onto a farthest member
of this family. For a selected nonzero row, the projection subtracts
the row normal scaled by the signed residual divided by the squared
Euclidean norm of that normal.

If the system has a nonnegative solution, the iterates converge to one
from every initial point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

section
noncomputable section
open Set Metric InnerProductSpace
namespace EuclideanGreedyLinearFeasibility
variable {m n : ℕ}

/- Linear equality feasibility in the nonnegative orthant, with the Euclidean norm. -/
def IsFeasible (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j, inner ℝ (a j) x = b j) ∧ ∀ l, 0 ≤ x l

/- The row hyperplanes and the nonnegative orthant form one finite family. -/
def constraintSet (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (j : Fin (m+1)) : Set (EuclideanSpace ℝ (Fin n)) :=
  if h : j.val < m then {x | inner ℝ (a ⟨j.val,h⟩) x = b ⟨j.val,h⟩}
  else {x | ∀ l, 0 ≤ x l}

theorem mem_all_constraintSet_iff (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ⋂ j, constraintSet a b j ↔ IsFeasible a b x := by
  constructor
  · intro hx
    constructor
    · intro j
      simpa [constraintSet] using mem_iInter.mp hx j.castSucc
    · simpa [constraintSet] using mem_iInter.mp hx (Fin.last m)
  · rintro ⟨hrow, hpos⟩
    apply mem_iInter.mpr
    intro j
    by_cases hj : j.val < m
    · simpa only [constraintSet, dite_eq_left hj, mem_ofPred_eq] using hrow ⟨j.val,hj⟩
    · simpa only [constraintSet, dite_eq_right hj, mem_ofPred_eq] using hpos

theorem constraintSet_closed (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (j : Fin (m+1)) : IsClosed (constraintSet a b j) := by
  by_cases hj : j.val < m
  · simp only [constraintSet, dite_eq_left hj]
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  · simp only [constraintSet, dite_eq_right hj, ofPred_forall]
    exact isClosed_iInter (fun l => isClosed_le continuous_const (PiLp.continuous_apply 2 _ l))

theorem constraintSet_convex (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (j : Fin (m+1)) : Convex ℝ (constraintSet a b j) := by
  by_cases hj : j.val < m
  · simp only [constraintSet, dite_eq_left hj]
    intro x hx y hy c d hc hd hcd
    change inner ℝ (a ⟨j.val,hj⟩) (c • x+d • y) = _
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, ← add_mul, hcd, one_mul]
  · simp only [constraintSet, dite_eq_right hj]
    intro x hx y hy c d hc hd hcd l
    change 0 ≤ c*x l+d*y l
    exact add_nonneg (mul_nonneg hc (hx l)) (mul_nonneg hd (hy l))

theorem constraintSet_nonempty (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (j : Fin (m+1)) : (constraintSet a b j).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, mem_iInter.mp ((mem_all_constraintSet_iff a b x).mpr hx) j⟩

/- Choose an actual farthest constraint; the selector's maximizing property is
proved from this finite maximum, rather than left as an algorithm hypothesis. -/
def selectedConstraint (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (m+1) :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun j => infDist x (constraintSet a b j)) Finset.univ_nonempty)

theorem selectedConstraint_max (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin (m+1)) :
    infDist x (constraintSet a b j) ≤ infDist x (constraintSet a b (selectedConstraint a b x)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j => infDist x (constraintSet a b j)) Finset.univ_nonempty)).2 j (Finset.mem_univ _)

/- Euclidean greedy linear feasibility. Each actual iterate is projected onto
an actual farthest row hyperplane or the nonnegative orthant. -/
def iterate (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  greedy_projection_method (constraintSet a b) (constraintSet_nonempty a b hne)
    (constraintSet_closed a b) (constraintSet_convex a b) (fun _ x => selectedConstraint a b x) x0

@[simp] theorem iterate_zero (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (x0 : EuclideanSpace ℝ (Fin n)) :
    iterate a b hne x0 0 = x0 := rfl

theorem iterate_succ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    iterate a b hne x0 (k+1) =
      metricProjection (constraintSet a b (selectedConstraint a b (iterate a b hne x0 k)))
        (constraintSet_nonempty a b hne _) (constraintSet_closed a b _) (constraintSet_convex a b _)
        (iterate a b hne x0 k) := rfl

/- The corrected Euclidean method converges to one nonnegative solution of all
the linear equalities. Compactness, residual decay and selector correctness are
derived internally; zero or redundant rows are allowed in a feasible problem. -/
theorem iterate_tendsto_feasible (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ p, IsFeasible a b p ∧ Filter.Tendsto (iterate a b hne x0) Filter.atTop (nhds p) := by
  have hinter : (⋂ j, constraintSet a b j).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_all_constraintSet_iff a b x).mpr hx⟩
  have hadm : greedy_projection_method_is_admissible (constraintSet a b)
      (constraintSet_nonempty a b hne) (constraintSet_closed a b) (constraintSet_convex a b)
      (fun _ x => selectedConstraint a b x) x0 := by
    intro k
    dsimp only
    intro j
    exact selectedConstraint_max a b _ j
  obtain ⟨p, hp, hconv⟩ := greedy_projection_method_tendsto_feasible hinter hadm
  exact ⟨p, (mem_all_constraintSet_iff a b p).mp hp, hconv⟩


private theorem hyperplane_projection_formula (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (ha : a ≠ 0) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hEq : C = {z | inner ℝ a z = b}) (hN : C.Nonempty)
    (hC : IsClosed C) (hV : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    projectionPoint C hN hC hV x =
      x-((inner ℝ a x-b)/‖a‖^2) • a := by
  subst C
  let c := (inner ℝ a x-b)/‖a‖^2
  let p := x-c • a
  have ha2 : ‖a‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hp : inner ℝ a p = b := by
    dsimp [p, c]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ha2]
    ring
  have hmin : IsMinOn (fun z => ‖z-x‖^2/2) {z | inner ℝ a z = b} p := by
    intro w hw
    have hxp : x-p = c • a := by dsimp [p]; module
    have hi : inner ℝ (x-p) (w-p) = 0 := by
      rw [hxp, real_inner_smul_left, inner_sub_right, hw, hp, sub_self, mul_zero]
    have hcross : inner ℝ (w-p) (p-x) = 0 := by
      rw [real_inner_comm, ← neg_sub x p, inner_neg_left, hi, neg_zero]
    have he : w-x = (w-p)+(p-x) := by abel
    have hn := norm_add_sq_real (w-p) (p-x)
    rw [← he, hcross] at hn
    change ‖p-x‖^2/2 ≤ ‖w-x‖^2/2
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [hn]
    nlinarith [sq_nonneg ‖w-p‖]
  exact (eq_projectionPoint_of_mem_isMinOn _ hN hC hV x hp hmin).symm

/- A selected nonzero row uses its Euclidean squared norm in the denominator.
This connects the geometric implementation to the explicit row-correction
formula and rules out the supremum-norm normalization bug. -/
theorem iterate_succ_of_selected_row (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ x, IsFeasible a b x) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m)
    (hsel : selectedConstraint a b (iterate a b hne x0 k) = j.castSucc) (ha : a j ≠ 0) :
    iterate a b hne x0 (k+1) = iterate a b hne x0 k-
      ((inner ℝ (a j) (iterate a b hne x0 k)-b j)/‖a j‖^2) • a j := by
  rw [iterate_succ, hsel]
  have hs : constraintSet a b j.castSucc = {z | inner ℝ (a j) z = b j} := by
    ext z
    simp [constraintSet]
  exact hyperplane_projection_formula (a j) (b j) ha (constraintSet a b j.castSucc) hs _ _ _ _

end EuclideanGreedyLinearFeasibility
