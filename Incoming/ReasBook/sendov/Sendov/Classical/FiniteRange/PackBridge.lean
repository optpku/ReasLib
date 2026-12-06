/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.IntegerMomentRecurrence
public meta import Mathlib.Tactic.Eqns
meta import Lean.ResolveName

/-!
# Computing the recurrence by a single exponentiation

Terence Tao's packing argument evaluates the row of `(g₀ + g₁t + g₂t²)^k` at
integer points. The base `β` packs each coefficient polynomial in `α` by
integer Horner evaluation, and `τ` packs the resulting row in `t`. This
two-dimensional Kronecker substitution computes the row as a single power
`G^k`, where `G` is the integer encoding of the quadratic. In the kernel,
one GMP-backed exponentiation replaces `Θ(k³)` interpreted list steps.
The source reports that at `k = 46` the computation dropped from hours to
about half a second.

Balanced extraction reads back the inner encodings in `2*k+1` steps when
the per-degree overflow bounds hold. Scaling the weights `1/(j+4)` by a
common multiple turns the moment into an integer polynomial in `α`. The
coefficient norms and length estimates bound the true digits without
computing the recurrence row. One integer comparison then verifies the
supplied numerator, with trailing zero padding allowed for evaluation.
-/

public section

namespace Sendov.Classical

open Polynomial.Int

namespace PackBridge

/-- Evaluate a dense integer coefficient list at a real point by Horner's rule. -/
@[expose, implicit_reducible] def pev (p : List ℤ) (x : ℝ) : ℝ :=
  Polynomial.Int.horner x p

theorem pev_nil (x : ℝ) : pev [] x = 0 :=
  horner_nil x

theorem pev_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    pev (a :: p) x = (a : ℝ) + x * pev p x :=
  horner_cons x a p

-- Named simplification uses the two Horner equations on explicit coefficient lists.
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.Meta.markAsRecursive ``pev

attribute [eqns pev_nil pev_cons] pev

end PackBridge

export PackBridge (pev)

run_cmd Lean.modifyEnv (fun env =>
  Lean.addAlias env `Sendov.Classical.qrow ``Polynomial.Int.quadraticPower)

export Polynomial.Int
  (wsum l1 qrow_entry_length_le wsum_length_le rowZ_bound wsum_bound pev_wsum_eq_of_packed)

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.PackBridge
Terence Tao's signed two-base packing formula for the quadratic power recurrence. -/
#check (_root_.Polynomial.Int.encoded_quadraticPower :
  ∀ (g₀ g₁ g₂ : List ℤ) (k : ℕ) (β τ : ℤ),
    encoded τ (encodeRow (quadraticPower g₀ g₁ g₂ k) β)
      = (encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)

#check (_root_.Polynomial.Int.unpack_quadraticPower :
  ∀ (g₀ g₁ g₂ : List ℤ) (k : ℕ) (β τ : ℤ) (hτ : 0 < τ)
    (hbound : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ),
    unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)
      = encodeRow (quadraticPower g₀ g₁ g₂ k) β)

#check (_root_.Polynomial.Int.wsum_eq_of_packed :
  ∀ (g₀ g₁ g₂ : List ℤ) (k : ℕ) (L β τ : ℤ) (Nmom : List ℤ)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hbτ : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ)
    (hbN : ∀ a ∈ Nmom, 2 * |a| < β)
    (hbW : ∀ a ∈ wsum L 0 (quadraticPower g₀ g₁ g₂ k), 2 * |a| < β)
    (hlen : Nmom.length = (wsum L 0 (quadraticPower g₀ g₁ g₂ k)).length)
    (hcheck : encodedWeightedSum L 0 (unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)) = encoded β Nmom),
    Nmom = wsum L 0 (quadraticPower g₀ g₁ g₂ k))

#check (_root_.Polynomial.Int.pev_wsum_eq_of_packed :
  ∀ (g₀ g₁ g₂ : List ℤ) (k m : ℕ) (L β τ : ℤ) (Nmom : List ℤ)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hbτ : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ)
    (hbN : ∀ a ∈ Nmom, 2 * |a| < β)
    (hbW : ∀ a ∈ wsum L 0 (quadraticPower g₀ g₁ g₂ k), 2 * |a| < β)
    (hlenN : Nmom.length ≤ m)
    (hlenW : (wsum L 0 (quadraticPower g₀ g₁ g₂ k)).length ≤ m)
    (hcheck : encodedWeightedSum L 0 (unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)) = encoded β Nmom)
    (α : ℝ),
    horner α Nmom = horner α (wsum L 0 (quadraticPower g₀ g₁ g₂ k)))

#check (_root_.Sendov.Classical.integral_moment_packed :
  ∀ (n k : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 ≤ α)
    (L : ℤ) (hL : 0 < L) (Nmom : List ℤ)
    (hdvd : ∀ j, j < 2 * k + 1 → ((0 : ℕ) + j + 4 : ℤ) ∣ L)
    (hNmom : horner α Nmom = horner α (wsum L 0 (quadraticPower (gg0 n) (gg1 n) (gg2 n) k))),
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k)
      = horner α Nmom / ((L : ℝ) * (2 * M n * (3 + α)) ^ k))

end Sendov.Classical
