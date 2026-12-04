/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Finite sums of concave functions

A pointwise finite sum of functions that are concave on a common convex set
is concave there. The empty sum is included as the constant zero function.
The result applies to functions valued in ordered additive monoids with a
distributive scalar action.
-/

@[expose] public section

section

universe u v

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- An extended-real-valued function is convex when its real epigraph is a convex subset
of `E × ℝ`. -/
end

open scoped BigOperators

section

variable {E : Type u}

/- The real epigraph of a pointwise supremum is the intersection of the real epigraphs. -/
end

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V]

/- The real epigraph of an affine precomposition is the preimage of the real epigraph
under the product of the affine map and the identity on real heights. -/
end

section

variable {E : Type u}
variable [AddCommMonoid E] [Module ℝ E]

/- A finite nonnegative weighted sum of convex extended-real-valued functions is convex
when each selected summand never takes the value `⊥`. -/
end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

namespace is_convex_function

/- A proper convex extended-real-valued function satisfies the two-point Jensen inequality
on its effective domain. -/
end is_convex_function

/- An extended-real-valued function excluding bottom on its effective domain is convex if
and only if its real-valued restriction is convex on that domain. -/
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Subtracting a real linear functional from a convex extended-real-valued function that avoids
bottom preserves convexity. -/
end

namespace Function

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- A convex real-valued function remains convex after coercion to `EReal`. -/
end

end Function

open scoped BigOperators
open Set
/- A finite sum of concave functions is concave on a convex set, including the empty sum. -/
theorem ConcaveOn.source0_finset_sum
    {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [DistribMulAction 𝕜 β]
    {d : Set E} (s : Finset ι) (f : ι → E → β)
    (hd : Convex 𝕜 d) (h : ∀ i ∈ s, ConcaveOn 𝕜 d (f i)) :
    ConcaveOn 𝕜 d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      refine ⟨hd, ?_⟩
      intro x hx y hy a b ha hb hab
      simp
  | @insert i s hi ih =>
      intro h
      have hiConc := h i (Finset.mem_insert_self i s)
      have hsConc := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi] using! hiConc.add hsConc
