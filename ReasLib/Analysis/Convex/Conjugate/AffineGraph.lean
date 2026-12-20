/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Data.EReal.RealBounds
import ReasLib.LinearAlgebra.Matrix.Dual
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conjugation of an affine function on a graph

This module computes the Fenchel conjugate of a Tucker-type partial affine
function. The primal function is affine on a graph given by coordinate equations
and takes value +∞ off the graph. Optimizing over the free coordinates gives
+∞ unless their linear coefficients cancel. The cancellation equations define
the dual graph and the remaining constant in the optimization gives the value there.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

open scoped BigOperators Matrix

open scoped Classical in
/-- Simplify the Fenchel-conjugate range term for a Tucker-type partial affine function.

Outside the primal constraint set, the function value is `⊤` and the range term is `⊥`. -/
lemma range_term_partialAffine_tucker_simp (n m : Nat) (α00 : Real) (α0 : Fin n → Real)
    (αi0 : Fin m → Real) (α : Fin m → Fin n → Real) (x xStar : Fin (n + m) → Real) :
    let f : (Fin (n + m) → Real) → EReal :=
      fun y =>
        if _ :
            (∀ i : Fin m,
              y (Fin.natAdd n i) =
                (∑ j : Fin n, α i j * y (Fin.castAdd m j)) - αi0 i) then
          ((∑ j : Fin n, α0 j * y (Fin.castAdd m j) - α00 : Real) : EReal)
        else
          ⊤
    (((x ⬝ᵥ xStar : Real) : EReal) - f x) =
      if _ :
          (∀ i : Fin m,
            x (Fin.natAdd n i) =
              (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
        ((x ⬝ᵥ xStar - (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) : Real) : EReal)
      else
        ⊥ := by
  classical
  dsimp
  by_cases hx :
      (∀ i : Fin m,
        x (Fin.natAdd n i) =
          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i)
  · -- Feasible: subtracting a real value stays finite.
    simp [hx]
  · -- Infeasible: subtracting `⊤` yields `⊥`.
    simp [hx]

/-- Expand the real expression `⟪x,x*⟫ - f(x)` for a Tucker-type partial affine function under the
primal feasibility constraint, grouping the free coordinates `x (Fin.castAdd m ·)`. -/
lemma range_term_partialAffine_tucker_real_formula (n m : Nat) (α00 : Real) (α0 : Fin n → Real)
    (αi0 : Fin m → Real) (α : Fin m → Fin n → Real) (x xStar : Fin (n + m) → Real)
    (hx :
      ∀ i : Fin m,
        x (Fin.natAdd n i) =
          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) :
    let xHead : Fin n → Real := fun j => x (Fin.castAdd m j)
    let coeff : Fin n → Real :=
      fun j =>
        xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j
    let const : Real := α00 - (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i))
    x ⬝ᵥ xStar - (∑ j : Fin n, α0 j * xHead j - α00) =
      (∑ j : Fin n, xHead j * coeff j) + const := by
  classical
  dsimp
  -- Split the dot product into head and tail sums, and rewrite the tail coordinates using `hx`.
  have hdot :
      x ⬝ᵥ xStar =
        (∑ j : Fin n, x (Fin.castAdd m j) * xStar (Fin.castAdd m j)) +
          (∑ i : Fin m,
              ((∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) *
                xStar (Fin.natAdd n i)) := by
    simp [dotProduct, Fin.sum_univ_add, hx]
  -- Separate the tail sum into the part linear in the head variables and the constant part.
  have htail :
      (∑ i : Fin m,
          ((∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) * xStar (Fin.natAdd n i)) =
        (∑ i : Fin m,
              (∑ j : Fin n, α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)) -
          (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i)) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  -- Swap the order of summation in the bilinear term.
  have hswap :
      (∑ i : Fin m,
          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)) =
        ∑ j : Fin n, x (Fin.castAdd m j) * (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := by
    -- Expand the inner sum and swap, then factor out the head coordinate.
    calc
      (∑ i : Fin m,
          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)) =
          ∑ i : Fin m,
            ∑ j : Fin n, (α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              simpa [mul_assoc] using
                (Finset.sum_mul (s := Finset.univ)
                  (f := fun j : Fin n => α i j * x (Fin.castAdd m j))
                  (a := xStar (Fin.natAdd n i)))
      _ = ∑ j : Fin n,
            ∑ i : Fin m, (α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i) := by
            simpa using
              (Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
                (t := (Finset.univ : Finset (Fin n)))
                (f := fun i j => (α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)))
      _ = ∑ j : Fin n,
            x (Fin.castAdd m j) * (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            -- Factor `x (Fin.castAdd m j)` out of the sum over `i`.
            calc
              (∑ i : Fin m, (α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)) =
                  ∑ i : Fin m,
                    x (Fin.castAdd m j) * (α i j * xStar (Fin.natAdd n i)) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                simp [mul_left_comm, mul_comm]
              _ = x (Fin.castAdd m j) * (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := by
                simpa using
                  (Finset.mul_sum (a := x (Fin.castAdd m j)) (s := Finset.univ)
                    (f := fun i : Fin m => α i j * xStar (Fin.natAdd n i))).symm
  -- Assemble and group by head variables.
  calc
    x ⬝ᵥ xStar - (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) =
        ((∑ j : Fin n, x (Fin.castAdd m j) * xStar (Fin.castAdd m j)) +
            (∑ i : Fin m,
                ((∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) *
                  xStar (Fin.natAdd n i))) -
          (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) := by
        simp [hdot]
    _ =
        ((∑ j : Fin n, x (Fin.castAdd m j) * xStar (Fin.castAdd m j)) +
            ((∑ i : Fin m,
                  (∑ j : Fin n, α i j * x (Fin.castAdd m j)) * xStar (Fin.natAdd n i)) -
              (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i)))) -
          (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) := by
        simp [htail]
    _ =
        ((∑ j : Fin n, x (Fin.castAdd m j) * xStar (Fin.castAdd m j)) +
            (∑ j : Fin n,
              x (Fin.castAdd m j) * (∑ i : Fin m, α i j * xStar (Fin.natAdd n i))) -
            (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i))) -
          (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) := by
        simp [hswap, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ =
        ((∑ j : Fin n,
              x (Fin.castAdd m j) *
                (xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j)) +
            (α00 - (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i)))) := by
        -- Group the head sums and collect the remaining constant term.
        ring_nf
        -- Normalize the grouped head sum using linearity of `∑`.
        -- The remaining goals are purely about distributing multiplication over addition/subtraction.
        simp [Finset.sum_add_distrib, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm]
    _ = (∑ j : Fin n,
            x (Fin.castAdd m j) *
              (xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j)) +
          (α00 - (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i))) := by
        rfl

/-- The dual feasibility constraint in Tucker form is equivalent to vanishing of the
coefficients of the free primal variables in the conjugate range term. -/
lemma tucker_dualConstraint_iff_coeff_eq_zero (n m : Nat) (α0 : Fin n → Real)
    (α : Fin m → Fin n → Real) (xStar : Fin (n + m) → Real) :
    let coeff : Fin n → Real :=
      fun j =>
        xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j
    (∀ j : Fin n,
        xStar (Fin.castAdd m j) =
          (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j) ↔
      (∀ j : Fin n, coeff j = 0) := by
  classical
  dsimp
  constructor
  · intro hxStar j
    -- Substitute the dual constraint and simplify the coefficient.
    calc
      xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j
          =
          ((∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j) +
              (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j := by
              simp [hxStar j]
      _ = (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) +
            (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := by
            ring
      _ = 0 := by
            simp
  · intro hcoeff j
    -- Extract the equality `xStar_head = α0 - ∑ α * tail` from `coeff j = 0`.
    have h0 : xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j = 0 :=
      hcoeff j
    have hx :
        xStar (Fin.castAdd m j) =
          α0 j - (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := by
      linarith [h0]
    -- Rewrite the right-hand side as a sum over `(-α)`.
    calc
      xStar (Fin.castAdd m j)
          = α0 j - (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) := hx
      _ = (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j := by
        simp [sub_eq_add_neg, add_comm]

namespace ERealConvex

open scoped Classical in
/-- Let `f` be an `n`-dimensional partial affine function on `ℝ^N` with `0 < n < N`
and `m = N - n`, given (after a partition of coordinates `x = (ξ₁, …, ξ_N)`) by a Tucker-type
representation:

`f(x) = (∑_{j=1}^n α₀ⱼ ξⱼ - α₀₀)` if `ξ_{n+i} = ∑_{j=1}^n αᵢⱼ ξⱼ - αᵢ₀` for `i = 1, …, m`,
and `f(x) = +∞` otherwise.

Then the conjugate `f*` is:

`f*(x*) = (∑_{i=1}^m β₀ᵢ ξ*_{n+i} - β₀₀)` if `ξ*ⱼ = ∑_{i=1}^m βⱼᵢ ξ*_{n+i} - βⱼ₀`
for `j = 1, …, n`, and `f*(x*) = +∞` otherwise, where `βⱼᵢ = -αᵢⱼ` for all
`i ∈ {0, …, m}`, `j ∈ {0, …, n}`. -/
theorem fenchelConjugate_partialAffine_tucker (n m : Nat) (hn : 0 < n) (hm : 0 < m) (α00 : Real)
    (α0 : Fin n → Real) (αi0 : Fin m → Real) (α : Fin m → Fin n → Real) :
    let f : (Fin (n + m) → Real) → EReal :=
      fun x =>
        if _ :
            (∀ i : Fin m,
              x (Fin.natAdd n i) =
                (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
          ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
        else
          ⊤
    let fStar : (Fin (n + m) → Real) → EReal :=
      fun xStar =>
        if _ :
            (∀ j : Fin n,
              xStar (Fin.castAdd m j) =
                (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j) then
          ((∑ i : Fin m, (-αi0 i) * xStar (Fin.natAdd n i) + α00 : Real) : EReal)
        else
          ⊤
    ERealConvex.fenchelConjugate f = fStar := by
  classical
  have _hn' : n ≠ 0 := Nat.ne_of_gt hn
  have _hm' : m ≠ 0 := Nat.ne_of_gt hm
  dsimp
  ext xStar
  -- Abbreviate the coefficient vector and constant term appearing in the reduced range expression.
  let coeff : Fin n → Real :=
    fun j =>
      xStar (Fin.castAdd m j) + (∑ i : Fin m, α i j * xStar (Fin.natAdd n i)) - α0 j
  let const : Real := α00 - (∑ i : Fin m, αi0 i * xStar (Fin.natAdd n i))
  have hconst :
      (∑ i : Fin m, (-αi0 i) * xStar (Fin.natAdd n i) + α00 : Real) = const := by
    simp [const, sub_eq_add_neg, add_comm]
  unfold ERealConvex.fenchelConjugate
  by_cases hxStar :
      (∀ j : Fin n,
        xStar (Fin.castAdd m j) =
          (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j)
  · -- Dual-feasible: the supremum is the constant value.
    rw [ite_eq_left hxStar]
    have hRHS :
        (((∑ i : Fin m, (-αi0 i) * xStar (Fin.natAdd n i) : Real) : EReal) + (α00 : EReal)) =
          (const : EReal) := by
      -- Rewrite the `EReal` sum as a coercion of a real sum, then use `hconst`.
      calc
        (((∑ i : Fin m, (-αi0 i) * xStar (Fin.natAdd n i) : Real) : EReal) + (α00 : EReal)) =
            ((∑ i : Fin m, (-αi0 i) * xStar (Fin.natAdd n i) + α00 : Real) : EReal) := by
          simp
        _ = (const : EReal) := by
          simpa using congrArg (fun r : Real => (r : EReal)) hconst
    -- Rewrite the right-hand side into the `const` form.
    rw [hRHS]
    have hcoeff0 : ∀ j : Fin n, coeff j = 0 := by
      have hiff :=
        tucker_dualConstraint_iff_coeff_eq_zero (n := n) (m := m) (α0 := α0) (α := α)
          (xStar := xStar)
      simpa [coeff] using (hiff.1 hxStar)
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro y ⟨x, rfl⟩
      have hsimp :=
        range_term_partialAffine_tucker_simp (n := n) (m := m) (α00 := α00) (α0 := α0)
          (αi0 := αi0) (α := α) (x := x) (xStar := xStar)
      by_cases hx :
          (∀ i : Fin m,
            x (Fin.natAdd n i) =
              (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i)
      · -- Feasible points: the range term collapses to the constant.
        have hreal :=
          range_term_partialAffine_tucker_real_formula (n := n) (m := m) (α00 := α00) (α0 := α0)
            (αi0 := αi0) (α := α) (x := x) (xStar := xStar) hx
        have hcollapse :
            x ⬝ᵥ xStar - (∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00) = const := by
          simpa [coeff, const, hcoeff0] using hreal
        -- Use the simplification lemma to reduce the `EReal` range term.
        have :
            (((x ⬝ᵥ xStar : Real) : EReal) -
                (if h :
                    (∀ i : Fin m,
                      x (Fin.natAdd n i) =
                        (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                  ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                else
                  ⊤)) =
              (const : EReal) := by
          -- The `if`-guard is `hx`, and we use `hcollapse` to evaluate the real expression.
          simpa [hx, hcollapse] using hsimp
        exact le_of_eq this
      · -- Infeasible points contribute `⊥`.
        simp [hx]
    · -- Lower bound: pick an explicit feasible point (head = 0, tail determined by the constraints).
      let xHead0 : Fin n → Real := fun _ => 0
      let xTail0 : Fin m → Real := fun i => (∑ j : Fin n, α i j * xHead0 j) - αi0 i
      let x0 : Fin (n + m) → Real := Fin.addCases xHead0 xTail0
      have hx0 :
          (∀ i : Fin m,
            x0 (Fin.natAdd n i) =
              (∑ j : Fin n, α i j * x0 (Fin.castAdd m j)) - αi0 i) := by
        intro i
        simp [x0, xTail0, xHead0]
      have hreal0 :=
        range_term_partialAffine_tucker_real_formula (n := n) (m := m) (α00 := α00) (α0 := α0)
          (αi0 := αi0) (α := α) (x := x0) (xStar := xStar) hx0
      have hcollapse0 :
          x0 ⬝ᵥ xStar - (∑ j : Fin n, α0 j * x0 (Fin.castAdd m j) - α00) = const := by
        simpa [coeff, const, hcoeff0, x0, xHead0] using hreal0
      have hsimp0 :=
        range_term_partialAffine_tucker_simp (n := n) (m := m) (α00 := α00) (α0 := α0)
          (αi0 := αi0) (α := α) (x := x0) (xStar := xStar)
      have hx0term :
          (((x0 ⬝ᵥ xStar : Real) : EReal) -
                (if h :
                    (∀ i : Fin m,
                      x0 (Fin.natAdd n i) =
                        (∑ j : Fin n, α i j * x0 (Fin.castAdd m j)) - αi0 i) then
                  ((∑ j : Fin n, α0 j * x0 (Fin.castAdd m j) - α00 : Real) : EReal)
                else
                  ⊤)) =
              (const : EReal) := by
        simpa [hx0, hcollapse0] using hsimp0
      -- Evaluate the supremum at `x0`.
      have hx0_le_sSup :
          (((x0 ⬝ᵥ xStar : Real) : EReal) -
                (if h :
                    (∀ i : Fin m,
                      x0 (Fin.natAdd n i) =
                        (∑ j : Fin n, α i j * x0 (Fin.castAdd m j)) - αi0 i) then
                  ((∑ j : Fin n, α0 j * x0 (Fin.castAdd m j) - α00 : Real) : EReal)
                else
                  ⊤)) ≤
            sSup (Set.range fun x : Fin (n + m) → Real =>
              (((x ⬝ᵥ xStar : Real) : EReal) -
                (if h :
                    (∀ i : Fin m,
                      x (Fin.natAdd n i) =
                        (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                  ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                else
                  ⊤))) := by
        exact le_sSup ⟨x0, rfl⟩
      have hle : (const : EReal) ≤
          sSup (Set.range fun x : Fin (n + m) → Real =>
            (((x ⬝ᵥ xStar : Real) : EReal) -
              (if h :
                  (∀ i : Fin m,
                    x (Fin.natAdd n i) =
                      (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
              else
                ⊤))) := by
        -- Rewrite the witness value using `hx0term`.
        calc
          (const : EReal) =
              (((x0 ⬝ᵥ xStar : Real) : EReal) -
                  (if h :
                      (∀ i : Fin m,
                        x0 (Fin.natAdd n i) =
                          (∑ j : Fin n, α i j * x0 (Fin.castAdd m j)) - αi0 i) then
                    ((∑ j : Fin n, α0 j * x0 (Fin.castAdd m j) - α00 : Real) : EReal)
                  else
                    ⊤)) := by
                simpa using hx0term.symm
          _ ≤
              sSup (Set.range fun x : Fin (n + m) → Real =>
                (((x ⬝ᵥ xStar : Real) : EReal) -
                  (if h :
                      (∀ i : Fin m,
                        x (Fin.natAdd n i) =
                          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                    ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                  else
                    ⊤))) := hx0_le_sSup
      exact hle
  · -- Dual-infeasible: the supremum is `⊤`.
    rw [ite_eq_right hxStar]
    -- Show `sSup ... = ⊤` by comparing all real upper bounds.
    refine EReal.eq_of_forall_le_coe_iff (a := _) (b := (⊤ : EReal)) (fun μ => ?_)
    constructor
    · intro hle
      -- Derive a contradiction by building a feasible `x` with range term at least `μ + 1`.
      have hiff :=
        tucker_dualConstraint_iff_coeff_eq_zero (n := n) (m := m) (α0 := α0) (α := α)
          (xStar := xStar)
      have hnot_all : ¬ (∀ j : Fin n, coeff j = 0) := by
        intro h0
        have : (∀ j : Fin n,
            xStar (Fin.castAdd m j) =
              (∑ i : Fin m, (-α i j) * xStar (Fin.natAdd n i)) + α0 j) := by
          simpa [coeff] using (hiff.2 h0)
        exact hxStar this
      have hcoeff_exists : ∃ j : Fin n, coeff j ≠ 0 := by
        simpa [not_forall] using hnot_all
      rcases
          exists_head_makes_linear_combo_arbitrarily_large (coeff := coeff) (const := const)
            hcoeff_exists (μ + 1) with
        ⟨xHead, hμ⟩
      -- Build a feasible `x` from `xHead`.
      let xFeasTail : Fin m → Real :=
        fun i => (∑ j : Fin n, α i j * xHead j) - αi0 i
      let xFeas : Fin (n + m) → Real := Fin.addCases xHead xFeasTail
      have hxFeas :
          (∀ i : Fin m,
            xFeas (Fin.natAdd n i) =
              (∑ j : Fin n, α i j * xFeas (Fin.castAdd m j)) - αi0 i) := by
        intro i
        simp [xFeas, xFeasTail]
      have hsimp :=
        range_term_partialAffine_tucker_simp (n := n) (m := m) (α00 := α00) (α0 := α0)
          (αi0 := αi0) (α := α) (x := xFeas) (xStar := xStar)
      have hreal :=
        range_term_partialAffine_tucker_real_formula (n := n) (m := m) (α00 := α00) (α0 := α0)
          (αi0 := αi0) (α := α) (x := xFeas) (xStar := xStar) hxFeas
      have hcollapse :
          xFeas ⬝ᵥ xStar - (∑ j : Fin n, α0 j * xFeas (Fin.castAdd m j) - α00) =
            (∑ j : Fin n, xHead j * coeff j) + const := by
        -- Identify the head coordinates of `xFeas` with `xHead`.
        simpa [xFeas] using hreal
      have hrange :
          (((xFeas ⬝ᵥ xStar : Real) : EReal) -
                (if h :
                    (∀ i : Fin m,
                      xFeas (Fin.natAdd n i) =
                        (∑ j : Fin n, α i j * xFeas (Fin.castAdd m j)) - αi0 i) then
                  ((∑ j : Fin n, α0 j * xFeas (Fin.castAdd m j) - α00 : Real) : EReal)
                else
                  ⊤)) =
            (((∑ j : Fin n, xHead j * coeff j) + const : Real) : EReal) := by
        -- Reduce to the real expression using feasibility.
        simpa [hxFeas, hcollapse] using hsimp
      have hμE :
          ((μ + 1 : Real) : EReal) ≤
            (((∑ j : Fin n, xHead j * coeff j) + const : Real) : EReal) := by
        exact_mod_cast hμ
      have hx_le_sSup :
          (((∑ j : Fin n, xHead j * coeff j) + const : Real) : EReal) ≤
            sSup
              (Set.range fun x : Fin (n + m) → Real =>
                (((x ⬝ᵥ xStar : Real) : EReal) -
                  (if h :
                      (∀ i : Fin m,
                        x (Fin.natAdd n i) =
                          (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                    ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                    else
                      ⊤))) := by
        -- `xFeas` provides a witness in the range.
        have hxFeas_le :
            (((xFeas ⬝ᵥ xStar : Real) : EReal) -
                  (if h :
                      (∀ i : Fin m,
                        xFeas (Fin.natAdd n i) =
                          (∑ j : Fin n, α i j * xFeas (Fin.castAdd m j)) - αi0 i) then
                    ((∑ j : Fin n, α0 j * xFeas (Fin.castAdd m j) - α00 : Real) : EReal)
                  else
                    ⊤)) ≤
              sSup
                (Set.range fun x : Fin (n + m) → Real =>
                  (((x ⬝ᵥ xStar : Real) : EReal) -
                    (if h :
                        (∀ i : Fin m,
                          x (Fin.natAdd n i) =
                            (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                      ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                    else
                      ⊤))) := by
          exact le_sSup ⟨xFeas, rfl⟩
        -- Rewrite the left-hand side using `hrange`.
        calc
          (((∑ j : Fin n, xHead j * coeff j) + const : Real) : EReal) =
              (((xFeas ⬝ᵥ xStar : Real) : EReal) -
                  (if h :
                      (∀ i : Fin m,
                        xFeas (Fin.natAdd n i) =
                          (∑ j : Fin n, α i j * xFeas (Fin.castAdd m j)) - αi0 i) then
                    ((∑ j : Fin n, α0 j * xFeas (Fin.castAdd m j) - α00 : Real) : EReal)
                  else
                    ⊤)) := by
                simpa using hrange.symm
          _ ≤
              sSup
                (Set.range fun x : Fin (n + m) → Real =>
                  (((x ⬝ᵥ xStar : Real) : EReal) -
                    (if h :
                        (∀ i : Fin m,
                          x (Fin.natAdd n i) =
                            (∑ j : Fin n, α i j * x (Fin.castAdd m j)) - αi0 i) then
                      ((∑ j : Fin n, α0 j * x (Fin.castAdd m j) - α00 : Real) : EReal)
                    else
                      ⊤))) := hxFeas_le
      have hcontra :
          ((μ + 1 : Real) : EReal) ≤ (μ : EReal) :=
        le_trans hμE (le_trans hx_le_sSup hle)
      have : (μ + 1 : Real) ≤ μ := (EReal.coe_le_coe_iff).1 hcontra
      have : False := by linarith
      exact False.elim this
    · intro htop
      simp at htop

end ERealConvex
