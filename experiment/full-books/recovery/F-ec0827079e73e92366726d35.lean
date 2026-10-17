import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ec0827079e73e92366726d35

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open Matrix
open Matrix.PosDef

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Proposition 4.13 is `source-facing`: the genuine new content here is the affine-range
description of the conjugate of a positive-semidefinite quadratic together with the source-facing
range witness for the finite branch. The `core/canonical` owners for the quadratic itself and for
the Euclidean Fenchel conjugate on `ℝ^n` are already `quadratic_affine_function` and
`conjugate_function_primal` / `f∗`, so this file stays on the canonical
`EuclideanSpace ℝ (Fin n)` owner surface instead of introducing local identity-matrix instance
plumbing or a choice-built pseudoinverse wrapper. -/

recall quadratic_affine_function
recall conjugate_function_primal

/-  The affine set `b + Range(A)` appearing in the conjugate formula for a convex quadratic. -/

def recovered_0
    (A : Matrix (Fin n) (Fin n) ℝ) (b : E) : Set E :=
  {y | y - b ∈ LinearMap.range A.toEuclideanLin}

/-  Membership in `quadratic_affine_range A b` is equivalent to the translated vector `y - b`
lying in `Range(A)`. -/

example : @recovered_0 = @_root_.quadratic_affine_range := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : E) :
    y ∈ quadratic_affine_range A b ↔ y - b ∈ LinearMap.range A.toEuclideanLin := by
  first
  | exact _root_.mem_quadratic_affine_range_iff
  | exact _root_.mem_quadratic_affine_range_iff (A := A) (b := b) (y := y)
  | solve | apply _root_.mem_quadratic_affine_range_iff <;> assumption

#print axioms recovered_1

private lemma recovered_2 (y x : E) :
    inner ℝ y x = dotProduct y x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_13.0.inner_eq_dotProduct")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_13.0.inner_eq_dotProduct") (y := y) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_13.0.inner_eq_dotProduct") <;> assumption

#print axioms recovered_2

lemma recovered_3 (φ : E → ℝ) (x : E) :
    sSup (Set.range fun z : E ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  first
  | exact _root_.erealSsupCoeRangeEq_iff_isMaxOn
  | exact _root_.erealSsupCoeRangeEq_iff_isMaxOn (φ := φ) (x := x)
  | solve | apply _root_.erealSsupCoeRangeEq_iff_isMaxOn <;> assumption

#print axioms recovered_3

lemma recovered_4
    (A : Matrix (Fin n) (Fin n) ℝ) (b y v : E) (c α : ℝ) (hv : A *ᵥ v = 0) :
    dotProduct y (α • v) - quadratic_affine_function A b c (α • v) =
      α * dotProduct (y - b) v - c := by
  first
  | exact _root_.quadraticAffineObjective_on_kernel_ray
  | exact _root_.quadraticAffineObjective_on_kernel_ray (A := A) (b := b) (y := y) (v := v) (c := c) (α := α) (hv := hv)
  | solve | apply _root_.quadraticAffineObjective_on_kernel_ray <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (y : E)
    (hy : y ∈ LinearMap.range A.toEuclideanLin) :
    ∃! x : E, x ∈ LinearMap.range A.toEuclideanLin ∧ A *ᵥ x = y := by
  first
  | exact _root_.quadratic_positive_semidefinite_range_preimage_existsUnique
  | exact _root_.quadratic_positive_semidefinite_range_preimage_existsUnique (A := A) (hA := hA) (y := y) (hy := hy)
  | solve | apply _root_.quadratic_positive_semidefinite_range_preimage_existsUnique <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y x : E) (c : ℝ)
    (hx : x ∈ LinearMap.range A.toEuclideanLin) (hAx : A *ᵥ x = y - b) :
    ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y =
      (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal) := by
  first
  | exact _root_.convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range
  | exact _root_.convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range (A := A) (hA := hA) (b := b) (y := y) (x := x) (c := c) (hx := hx) (hAx := hAx)
  | solve | apply _root_.convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range <;> assumption

#print axioms recovered_6

theorem recovered_7
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y : E) (c : ℝ)
    (hy : y ∉ quadratic_affine_range A b) :
    ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y = ⊤ := by
  first
  | exact _root_.convex_quadratic_function_conjugate_eq_top
  | exact _root_.convex_quadratic_function_conjugate_eq_top (A := A) (hA := hA) (b := b) (y := y) (c := c) (hy := hy)
  | solve | apply _root_.convex_quadratic_function_conjugate_eq_top <;> assumption

#print axioms recovered_7

theorem recovered_8
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b y : E) (c : ℝ) :
    (y ∈ quadratic_affine_range A b →
      ∃ x : E,
        x ∈ LinearMap.range A.toEuclideanLin ∧
          A *ᵥ x = y - b ∧
          ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y =
            (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal)) ∧
      (y ∉ quadratic_affine_range A b →
        ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y = ⊤) := by
  first
  | exact _root_.convex_quadratic_function_conjugate_eq
  | exact _root_.convex_quadratic_function_conjugate_eq (A := A) (hA := hA) (b := b) (y := y) (c := c)
  | solve | apply _root_.convex_quadratic_function_conjugate_eq <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_ec0827079e73e92366726d35
