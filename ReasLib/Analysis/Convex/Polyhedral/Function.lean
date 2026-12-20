/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import Mathlib.Tactic

/-!
# Polyhedral and finitely generated convex functions

A polyhedral convex function on real coordinate space has a polyhedral
epigraph after the height is appended as the last coordinate.

A finitely generated convex function gives each value as the infimum of
linear combinations of finitely many scalar costs. The coefficients are
nonnegative, the coefficients in an initial block sum to one, and the
same coefficients combine the generating vectors to give the input point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

/-- Text 19.0.8: A convex function `f : ℝ^n → (-∞, +∞]` is called polyhedral convex if its
epigraph `epi f = {(x, μ) ∈ ℝ^{n+1} | f x ≤ μ}` is a polyhedral convex set in `ℝ^{n+1}`. -/
def IsPolyhedralConvexFunction (n : ℕ) (f : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
    IsPolyhedralConvexSet (n + 1)
      ((fun p => (prodLinearEquiv_append (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f)

/-- Text 19.0.10: A convex function `f` is finitely generated if there exist vectors
`a₁, …, a_m` and scalars `α_i` such that for every `x`, `f x` is the infimum of
`∑ i, λ i * α i` over coefficients `λ_i` with `∑ i, λ i • a_i = x`,
`∑_{i < k} λ_i = 1`, and `λ_i ≥ 0` for all `i = 1, …, m`. -/
def IsFinitelyGeneratedConvexFunction (n : ℕ) (f : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
    ∃ (k m : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ),
      k ≤ m ∧
        ∀ x,
          f x =
            sInf {r : EReal |
              ∃ (lam : Fin m → ℝ),
                (∀ j, (∑ i, lam i * a i j) = x j) ∧
                (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                  (fun i => lam i)) = 1 ∧
                (∀ i, 0 ≤ lam i) ∧
                r = ((∑ i, lam i * α i : ℝ) : EReal)}
