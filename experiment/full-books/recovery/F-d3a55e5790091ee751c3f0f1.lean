import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d3a55e5790091ee751c3f0f1



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open Matrix
open InnerProductSpace (toDualMap)

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

variable (A : Matrix (Fin n) (Fin n) ℝ) (b y : E) (c : ℝ)

/- Proposition 4.12 is `source-facing`: its primitive data are the quadratic coefficients `A`, `b`,
and `c`, and its main content is the explicit maximizer/value of the quadratic Fenchel objective on
`ℝ^n`. The `core/canonical` owners are already Chapter 4's `quadratic_affine_function` for the
primal quadratic and `conjugate_function_primal` / `f∗` for its Euclidean Fenchel conjugate, so
this file should reuse those owners rather than restating the same quadratic formula under
anonymous functions. -/

recall quadratic_affine_function
recall conjugate_function_primal

-- Semantic recall: Definition 4.4 already exposes the quadratic/conjugate bridge on the
-- source-facing Euclidean carrier `EuclideanSpace ℝ (Fin n)`, so the public statements here
-- should stay on that surface and use only the explicit solve map `Matrix.toEuclideanLin`.

-- Semantic recall: a `lean_leansearch` query for the quadratic/maximizer pattern only returned
-- matrix positive-definiteness infrastructure, so the Chapter 4 bridge theorems in
-- `Definition_4_4` remain the right local owner/API precedent here.
-- Route correction: the current source-facing `dotProduct` surface on `EuclideanSpace ℝ (Fin n)`
-- silently inserts unresolved coordinate coercions in Lean, so the next pass must first replace
-- that surface by an explicit coordinate map or an equivalent intrinsic `inner` formulation.
-- Proof sketch: complete the square in the rewritten objective from equation `(4.4.7)` to obtain
-- a negative definite quadratic centered at `A⁻¹ (y - b)` plus a constant. Since `hA` implies `A`
-- is positive definite, the centered quadratic term is nonpositive and vanishes exactly at
-- `x = A⁻¹ (y - b)`, yielding the greatest value there.
/-  Helper for Proposition 4.12: a real-valued range achieves the `EReal` supremum at `x`
exactly when `x` is a global maximizer on `Set.univ`. -/

lemma recovered_0
    {α : Type*} (φ : α → ℝ) (x : α) :
    sSup (Set.range fun z : α ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  first
  | exact _root_.ereal_sSup_coe_range_eq_iff_isMaxOn_univ
  | exact _root_.ereal_sSup_coe_range_eq_iff_isMaxOn_univ (α := α) (φ := φ) (x := x)
  | solve | apply _root_.ereal_sSup_coe_range_eq_iff_isMaxOn_univ <;> assumption

#print axioms recovered_0

lemma recovered_1 {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y x = dotProduct y.ofLp x.ofLp := by
  first
  | exact _root_.inner_eq_dotProduct
  | exact _root_.inner_eq_dotProduct (n := n) (y := y) (x := x)
  | solve | apply _root_.inner_eq_dotProduct <;> assumption

#print axioms recovered_1

lemma recovered_2 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (hA : A.PosDef) :
    A *ᵥ (Matrix.toEuclideanLin (A⁻¹) (y - b)).ofLp = (y - b).ofLp := by
  first
  | exact _root_.inverseSolve_mulVec_eq_sub
  | exact _root_.inverseSolve_mulVec_eq_sub (n := n) (A := A) (b := b) (y := y) (hA := hA)
  | solve | apply _root_.inverseSolve_mulVec_eq_sub <;> assumption

#print axioms recovered_2

lemma recovered_3 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hAx : A *ᵥ x.ofLp = (y - b).ofLp) :
    (-(1 / 2 : ℝ)) * dotProduct x.ofLp (A *ᵥ x.ofLp) - dotProduct (b - y).ofLp x.ofLp - c =
      (1 / 2 : ℝ) * dotProduct (y - b).ofLp x.ofLp - c := by
  first
  | exact _root_.rewrittenQuadraticObjective_eq_dualValue_of_stationary
  | exact _root_.rewrittenQuadraticObjective_eq_dualValue_of_stationary (n := n) (A := A) (b := b) (y := y) (c := c) (x := x) (hAx := hAx)
  | solve | apply _root_.rewrittenQuadraticObjective_eq_dualValue_of_stationary <;> assumption

#print axioms recovered_3

theorem recovered_4 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hA : A.PosDef) :
    IsMaxOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (-(1 / 2 : ℝ)) * dotProduct x.ofLp (A *ᵥ x.ofLp) - dotProduct (b - y).ofLp x.ofLp - c)
      Set.univ
      (Matrix.toEuclideanLin (A⁻¹) (y - b)) := by
  first
  | exact _root_.strictly_convex_quadratic_conjugate_isMaxOn
  | exact _root_.strictly_convex_quadratic_conjugate_isMaxOn (n := n) (A := A) (b := b) (y := y) (c := c) (hA := hA)
  | solve | apply _root_.strictly_convex_quadratic_conjugate_isMaxOn <;> assumption

#print axioms recovered_4

theorem recovered_5 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hA : A.PosDef) :
    ((fun x : EuclideanSpace ℝ (Fin n) ↦
        (quadratic_affine_function A b.ofLp c x.ofLp : EReal))∗) y =
      (((1 / 2 : ℝ) * dotProduct (y - b).ofLp
          (Matrix.toEuclideanLin (A⁻¹) (y - b)).ofLp - c : ℝ) :
        EReal) := by
  first
  | exact _root_.strictly_convex_quadratic_conjugate_eq
  | exact _root_.strictly_convex_quadratic_conjugate_eq (n := n) (A := A) (b := b) (y := y) (c := c) (hA := hA)
  | solve | apply _root_.strictly_convex_quadratic_conjugate_eq <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_d3a55e5790091ee751c3f0f1
