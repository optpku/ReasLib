/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.IntegerMomentRecurrence
public meta import Mathlib.Tactic.Eqns
meta import Lean.ResolveName

/-!
# Moments by a verified recurrence

`Sendov.Classical.integral_moment` computes `∫ t in 0..1, t ^ 3 * Q ^ k` as the multinomial double
sum `(M)`.  That formula is correct but has `Θ(k²)` terms, and expanding it with `simp`
becomes impossible around `k = 20`: at `n = 53` the 676-term expansion exhausts two million
heartbeats.

This file computes the same integral by a recurrence instead.  Clearing denominators with
`D = 2 (n-1) (3+α)`, the quadratic `D * Q` has *integer* coefficients as a polynomial in
`α`:

  `D * Q t = g₀ + g₁ t + g₂ t²`,  `g₀ = D`,  `g₁ = -2Dc`,  `g₂ = DA`,

so the coefficients of `(D * Q t) ^ k` in `t` satisfy

  `Rec (k+1) j = g₀ * Rec k j + g₁ * Rec k (j-1) + g₂ * Rec k (j-2)`,

which is just multiplication of the previous row by a fixed quadratic.  Integrating term by
term against `t ^ 3` then gives the moment.  This replaces `Θ(k²)` summands by `k` steps on
vectors of length `≤ 2k+1`.

The essential point is that the coefficients are held as *integers*, not as real
expressions: a recurrence carried out symbolically over `ℝ` would grow its terms by a factor
of three per step and reproduce the blow-up in another form.  So polynomials in `α` are
represented here by `List ℤ` (dense, lowest degree first) with their own arithmetic, and
`Sendov.Classical.pev` is the evaluation homomorphism into `ℝ`.  Everything a degree needs is then a
kernel computation on integer data.

## Main statements

* `Polynomial.Int.horner_add` and `Polynomial.Int.horner_multiplyPadded` specify how evaluation
  preserves addition and multiplication.
* `Polynomial.Int.evalRow_quadraticPower` evaluates the coefficient row of
  `(g₀ + g₁ t + g₂ t²) ^ k`.
* `Polynomial.Int.integral_weightedRow` computes the integral of a row against `t ^ (i+3)`.
* `Sendov.Classical.integral_moment_rec` specializes the recurrence formula to the Sendov moment.

The packing certificates use the source spellings of the recurrence and its equations.
The names with unchanged signatures resolve to the canonical constants and their equations.
The real evaluation views retain the coefficient-first argument order for rewriting.
-/

@[expose] public section

namespace Sendov.Classical

open Polynomial.Int

-- Direct aliases let named simplification use the canonical equations and keep the
-- row on both sides of the packed-moment identity definitionally identical.
run_cmd
  for (source, canonical) in [
      (`Sendov.Classical.padd, ``Polynomial.Int.add),
      (`Sendov.Classical.pmul, ``Polynomial.Int.multiplyPadded),
      (`Sendov.Classical.radd, ``Polynomial.Int.addRows),
      (`Sendov.Classical.rscale, ``Polynomial.Int.scaleRow),
      (`Sendov.Classical.qstep, ``Polynomial.Int.quadraticStep),
      (`Sendov.Classical.qrow, ``Polynomial.Int.quadraticPower),
      (`Sendov.Classical.irow, ``Polynomial.Int.weightedRow)] do
    Lean.modifyEnv (fun env => Lean.addAlias env source canonical)

/-- Evaluate a dense integer polynomial at a real point by Horner's rule. -/
@[implicit_reducible] def pev (p : List ℤ) (x : ℝ) : ℝ := horner x p

@[simp] lemma pev_nil (x : ℝ) : pev [] x = 0 := horner_nil x

@[simp] lemma pev_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    pev (a :: p) x = (a : ℝ) + x * pev p x :=
  horner_cons x a p

lemma pev_padd (p q : List ℤ) (x : ℝ) : pev (padd p q) x = pev p x + pev q x :=
  horner_add x p q

lemma pev_map_mul (a : ℤ) (q : List ℤ) (x : ℝ) :
    pev (q.map (fun b => a * b)) x = (a : ℝ) * pev q x :=
  horner_map_mul x a q

/-- Evaluate the coefficients at `α` and then evaluate the resulting row at `t`. -/
def rev : List (List ℤ) → ℝ → ℝ → ℝ := evalRow

@[simp] lemma rev_nil (α t : ℝ) : rev [] α t = 0 := evalRow_nil α t

@[simp] lemma rev_cons (p : List ℤ) (r : List (List ℤ)) (α t : ℝ) :
    rev (p :: r) α t = pev p α + t * rev r α t :=
  evalRow_cons p r α t

lemma rev_qrow (g₀ g₁ g₂ : List ℤ) (k : ℕ) (α t : ℝ) :
    rev (qrow g₀ g₁ g₂ k) α t = (pev g₀ α + pev g₁ α * t + pev g₂ α * t ^ 2) ^ k :=
  evalRow_quadraticPower g₀ g₁ g₂ k α t

-- Named simplification should use the recursive evaluation equations. The recursive
-- tag suppresses eager unfolding of the transparent views before these equations match.
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.Meta.markAsRecursive ``pev
  Lean.Meta.markAsRecursive ``rev

attribute [eqns pev_nil pev_cons] pev
attribute [eqns rev_nil rev_cons] rev

lemma irow_nil (i : ℕ) (α : ℝ) : irow [] i α = 0 := rfl

lemma irow_cons (p : List ℤ) (r : List (List ℤ)) (i : ℕ) (α : ℝ) :
    irow (p :: r) i α = pev p α / ((i : ℝ) + 4) + irow r (i + 1) α := rfl

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Recurrence
Terence Tao's recurrence for the moment of the classical Sendov quadratic. -/
#check (_root_.Sendov.Classical.integral_moment_rec :
  ∀ {n k : ℕ} {α D : ℝ} {g₀ g₁ g₂ : List ℤ}, D ≠ 0 →
    (∀ t : ℝ, D * Q n α t = pev g₀ α + pev g₁ α * t + pev g₂ α * t ^ 2) →
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k) = irow (qrow g₀ g₁ g₂ k) 0 α / D ^ k)

#check (_root_.Sendov.Classical.integral_moment_of :
  ∀ (n k : ℕ), 2 ≤ n → ∀ (α : ℝ), 0 ≤ α →
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k) =
      irow (qrow (gg0 n) (gg1 n) (gg2 n) k) 0 α / (2 * M n * (3 + α)) ^ k)

#check (_root_.Polynomial.Int.horner_add :
  ∀ (x : ℝ) (p q : List ℤ), pev (padd p q) x = pev p x + pev q x)
#check (_root_.Polynomial.Int.horner_map_mul :
  ∀ (x : ℝ) (a : ℤ) (q : List ℤ), pev (q.map (fun b => a * b)) x = (a : ℝ) * pev q x)
#check (_root_.Polynomial.Int.horner_multiplyPadded :
  ∀ (x : ℝ) (p q : List ℤ), pev (pmul p q) x = pev p x * pev q x)
#check (_root_.Polynomial.Int.evalRow_addRows :
  ∀ (r s : List (List ℤ)) (α t : ℝ), rev (radd r s) α t = rev r α t + rev s α t)
#check (_root_.Polynomial.Int.evalRow_scaleRow :
  ∀ (g : List ℤ) (r : List (List ℤ)) (α t : ℝ), rev (rscale g r) α t = pev g α * rev r α t)
#check (_root_.Polynomial.Int.evalRow_shift :
  ∀ (r : List (List ℤ)) (α t : ℝ), rev (([] : List ℤ) :: r) α t = t * rev r α t)
#check (_root_.Polynomial.Int.evalRow_quadraticPower :
  ∀ (g₀ g₁ g₂ : List ℤ) (k : ℕ) (α t : ℝ),
    rev (qrow g₀ g₁ g₂ k) α t = (pev g₀ α + pev g₁ α * t + pev g₂ α * t ^ 2) ^ k)
#check (_root_.Polynomial.Int.continuous_evalRow :
  ∀ (r : List (List ℤ)) (α : ℝ), Continuous fun t : ℝ => rev r α t)
#check (_root_.Polynomial.Int.integral_weightedRow :
  ∀ (r : List (List ℤ)) (i : ℕ) (α : ℝ),
    (∫ t in (0 : ℝ)..1, t ^ (i + 3) * rev r α t) = irow r i α)

end Sendov.Classical
