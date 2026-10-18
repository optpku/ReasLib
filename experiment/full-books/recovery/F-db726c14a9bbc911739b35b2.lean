import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_9.Halfspace
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_db726c14a9bbc911739b35b2






open WithLp (toLp)

noncomputable section

section

variable {n p : ℕ}

/- The row-halfspace owner layer for Algorithm 12.9 is `source-facing`: it records the
normals `a_i`, the halfspaces `C_i = {x | ⟪a_i, x⟫ ≤ b_i}`, and the
metric-projection bridge needed by the Algorithm 12.9 step-(b) formula. This
file packages that reusable rowwise layer so later files can import it
directly without importing the full algorithm item. -/

/-  The `i`th row of `A`, viewed as the halfspace normal `a_i ∈ ℝ^n`. -/

def recovered_0
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun j ↦ A i j)

/-  Evaluating the row-normal vector at coordinate `j` gives the matrix entry `A i j`. -/

example : @recovered_0 = @_root_.polyhedral_projection_halfspace_normal := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    polyhedral_projection_halfspace_normal A i j = A i j := by
  first
  | exact _root_.polyhedral_projection_halfspace_normal_apply
  | exact _root_.polyhedral_projection_halfspace_normal_apply (A := A) (i := i) (j := j)
  | solve | apply _root_.polyhedral_projection_halfspace_normal_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (A : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (polyhedral_projection_halfspace_normal A i) x = A.toEuclideanLin x i := by
  first
  | exact _root_.polyhedral_projection_halfspace_normal_inner
  | exact _root_.polyhedral_projection_halfspace_normal_inner (A := A) (i := i) (x := x)
  | solve | apply _root_.polyhedral_projection_halfspace_normal_inner <;> assumption

#print axioms recovered_2

def recovered_3
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  halfSpace (polyhedral_projection_halfspace_normal A i) (b i)

/-  Membership in the `i`th row halfspace is exactly the `i`th scalar inequality of `A x ≤ b`. -/

example : @recovered_3 = @_root_.polyhedral_projection_halfspace := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ polyhedral_projection_halfspace A b i ↔ A.toEuclideanLin x i ≤ b i := by
  first
  | exact _root_.mem_polyhedral_projection_halfspace_iff
  | exact _root_.mem_polyhedral_projection_halfspace_iff (A := A) (b := b) (i := i) (x := x)
  | solve | apply _root_.mem_polyhedral_projection_halfspace_iff <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    IsClosed (polyhedral_projection_halfspace A b i) := by
  first
  | exact _root_.polyhedral_projection_halfspace_isClosed
  | exact _root_.polyhedral_projection_halfspace_isClosed (A := A) (b := b) (i := i)
  | solve | apply _root_.polyhedral_projection_halfspace_isClosed <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    Convex ℝ (polyhedral_projection_halfspace A b i) := by
  first
  | exact _root_.polyhedral_projection_halfspace_convex
  | exact _root_.polyhedral_projection_halfspace_convex (A := A) (b := b) (i := i)
  | solve | apply _root_.polyhedral_projection_halfspace_convex <;> assumption

#print axioms recovered_6

theorem recovered_7
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hS_nonempty : (polyhedral_projection_feasible_set A b).Nonempty) (i : Fin p) :
    (polyhedral_projection_halfspace A b i).Nonempty := by
  first
  | exact _root_.polyhedral_projection_halfspace_nonempty_of_feasible_set_nonempty
  | exact _root_.polyhedral_projection_halfspace_nonempty_of_feasible_set_nonempty (A := A) (b := b) (hS_nonempty := hS_nonempty) (i := i)
  | solve | apply _root_.polyhedral_projection_halfspace_nonempty_of_feasible_set_nonempty <;> assumption

#print axioms recovered_7

theorem recovered_8
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (i : Fin p) (ha : polyhedral_projection_halfspace_normal A i ≠ 0) :
    (polyhedral_projection_halfspace A b i).Nonempty := by
  first
  | exact _root_.polyhedral_projection_halfspace_nonempty_of_normal_ne_zero
  | exact _root_.polyhedral_projection_halfspace_nonempty_of_normal_ne_zero (A := A) (b := b) (i := i) (ha := ha)
  | solve | apply _root_.polyhedral_projection_halfspace_nonempty_of_normal_ne_zero <;> assumption

#print axioms recovered_8

theorem recovered_9
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n))
    (ha : polyhedral_projection_halfspace_normal A i ≠ 0) :
    Pp[
        polyhedral_projection_halfspace A b i,
        polyhedral_projection_halfspace_nonempty_of_normal_ne_zero A b i ha,
        polyhedral_projection_halfspace_isClosed A b i,
        polyhedral_projection_halfspace_convex A b i] x =
      x - (((inner ℝ (polyhedral_projection_halfspace_normal A i) x - b i)⁺ /
        ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ)) •
        polyhedral_projection_halfspace_normal A i) := by
  first
  | exact _root_.polyhedral_projection_halfspace_projectionPoint_eq
  | exact _root_.polyhedral_projection_halfspace_projectionPoint_eq (A := A) (b := b) (i := i) (x := x) (ha := ha)
  | solve | apply _root_.polyhedral_projection_halfspace_projectionPoint_eq <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_db726c14a9bbc911739b35b2
