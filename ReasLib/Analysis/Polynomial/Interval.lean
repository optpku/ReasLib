/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Polynomial functions on closed intervals

A polynomial function on an ordered closed real interval is the restriction
of a real polynomial. The degree predicate records a witness with the
specified natural degree and a nonzero leading coefficient. Polynomial
restrictions are dense among bounded continuous functions on the interval
in the supremum norm. The Weierstrass approximation theorem is also stated
as a uniform pointwise error bound on a nondegenerate interval.

## References

* Terence Tao, *Analysis II*, Chapter 3, Section 3.8.
-/

public section

open Filter

/-- An interval function is polynomial if its endpoints are ordered and it agrees with a real polynomial. -/
@[expose] def IsPolynomialOn (a b : ℝ) (f : Set.Icc a b → ℝ) : Prop :=
  a ≤ b ∧ ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, f x = p.eval x.1

/-- A natural number `n` is the degree of `f` on `[a,b]` if `f` agrees on `[a,b]`
with a nonzero real polynomial of natDegree `n`. -/
@[expose] def IsPolynomialDegreeOn (a b : ℝ) (f : Set.Icc a b → ℝ) (n : ℕ) : Prop :=
  a ≤ b ∧
    ∃ p : Polynomial ℝ,
      (∀ x : Set.Icc a b, f x = p.eval x.1) ∧ p.natDegree = n ∧ p.coeff n ≠ 0

/-- The set of bounded continuous functions on `[a,b]` that are polynomial on `[a,b]`. -/
@[expose] def polynomialFunctionsOnIcc (a b : ℝ) :
    Set (BoundedContinuousFunction (Set.Icc a b) ℝ) :=
  {f | IsPolynomialOn a b f}

/-- For ordered endpoints, polynomial bounded continuous functions are the preimage of the
canonical subalgebra of polynomial continuous maps. -/
theorem polynomialFunctionsOnIcc_eq_preimage (a b : ℝ) (hab : a ≤ b) :
    polynomialFunctionsOnIcc a b =
      BoundedContinuousFunction.toContinuousMap ⁻¹'
        (polynomialFunctions (Set.Icc a b) : Set C(Set.Icc a b, ℝ)) := by
  ext f
  rw [Set.mem_preimage, polynomialFunctions_coe]
  constructor
  · rintro ⟨_, p, hp⟩
    refine ⟨p, ?_⟩
    ext x
    exact (hp x).symm
  · rintro ⟨p, hp⟩
    refine ⟨hab, p, ?_⟩
    intro x
    exact (congrArg (fun F : C(Set.Icc a b, ℝ) => F x) hp).symm

/-- The bounded continuous map induced by a polynomial is polynomial on an ordered interval. -/
lemma polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc
    (a b : ℝ) (h : a ≤ b) (p : Polynomial ℝ) :
    BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)) ∈
      polynomialFunctionsOnIcc a b := by
  change IsPolynomialOn a b
    (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)))
  refine ⟨h, ?_⟩
  refine ⟨p, ?_⟩
  intro x
  simp

/-- Every ball about a bounded continuous interval function contains a polynomial function. -/
private lemma polynomialFunctionsOnIcc_exists_mem_ball
    (a b : ℝ) (h : a ≤ b) (f : BoundedContinuousFunction (Set.Icc a b) ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ polynomialFunctionsOnIcc a b, dist g f < ε := by
  rcases exists_polynomial_near_continuousMap a b f.toContinuousMap ε hε with ⟨p, hp⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)), ?_, ?_⟩
  · exact polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc a b h p
  · simpa [← BoundedContinuousFunction.dist_toContinuousMap, dist_eq_norm] using! hp

/-- Polynomial bounded continuous functions are dense on every ordered real closed interval. -/
theorem polynomialFunctionsOnIcc_dense
    (a b : ℝ) (h : a ≤ b) :
    Dense (polynomialFunctionsOnIcc a b) := by
  refine Metric.dense_iff.2 ?_
  intro f ε hε
  rcases polynomialFunctionsOnIcc_exists_mem_ball a b h f ε hε with ⟨g, hg, hdist⟩
  refine ⟨g, ?_⟩
  exact ⟨hdist, hg⟩

/-- Every continuous real function on a nondegenerate closed interval admits uniform polynomial approximation. -/
theorem weierstrassApproximationOnIcc
    (a b : ℝ) (h : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  intro ε hε
  rcases exists_polynomial_near_continuousMap a b (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ε hε with ⟨p, hp⟩
  refine ⟨p, fun x => le_of_lt ?_⟩
  have hx := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm
    (p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ))) x) hp
  simpa [Real.norm_eq_abs] using hx
