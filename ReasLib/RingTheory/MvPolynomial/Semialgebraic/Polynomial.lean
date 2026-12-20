/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Polynomial pullbacks and vanishing on semialgebraic sets

The preimage of a semialgebraic set under a polynomial map is semialgebraic,
by substitution in the defining equations and inequalities.

A semialgebraic set with empty interior lies in the zero locus of a nonzero
polynomial. Every nonempty piece of a presentation must impose a nonzero
polynomial equation, since strict polynomial inequalities alone define an
open set. The product of the nonzero equation polynomials therefore vanishes
on the entire set.
-/

public section

open scoped BigOperators Topology

/-- Polynomial substitution preserves semialgebraicity under preimage. -/
lemma Set.isSemialgebraic_preimage_eval {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial κ ℝ) {S : Set (ι → ℝ)} (hS : S.isSemialgebraic) :
    ((fun x : κ → ℝ ↦ fun i ↦ MvPolynomial.eval x (P i)) ⁻¹' S).isSemialgebraic := by
  -- Substitute the polynomial tuple in both families of tests.
  obtain ⟨pieces, tests, eqPoly, ltPoly, hPresentation⟩ := Set.isSemialgebraic_iff.mp hS
  refine Set.isSemialgebraic_iff.mpr ⟨pieces, tests,
    fun i j ↦ MvPolynomial.bind₁ P (eqPoly i j),
    fun i j ↦ MvPolynomial.bind₁ P (ltPoly i j), ?_⟩
  intro x
  simpa only [Set.mem_preimage, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] using
    hPresentation (fun i ↦ MvPolynomial.eval x (P i))

/-- A semialgebraic set with empty interior lies in the zero locus
of a nonzero polynomial. -/
lemma Set.isSemialgebraic_exists_polynomial_vanishing {ι : Type*} [Finite ι]
    {S : Set (ι → ℝ)} (hS : S.isSemialgebraic) (hInterior : interior S = ∅) :
    ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
  classical
  obtain ⟨pieces, tests, eqPoly, ltPoly, hPresentation⟩ := Set.isSemialgebraic_iff.mp hS
  let factors := (Finset.univ : Finset (Fin pieces × Fin tests)).filter
    (fun i ↦ eqPoly i.1 i.2 ≠ 0)
  refine ⟨∏ i ∈ factors, eqPoly i.1 i.2,
    Finset.prod_ne_zero_iff.mpr (fun i hi ↦ (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  obtain ⟨piece, hTest⟩ := (hPresentation x).mp hx
  -- If every equality in this clause were zero, its strict tests would give an open set.
  have hex : ∃ test, eqPoly piece test ≠ 0 := by
    by_contra! hZero
    let U := ⋂ test, {y | MvPolynomial.eval y (ltPoly piece test) < 0}
    have hOpen : IsOpen U := isOpen_iInter_of_finite (fun test ↦
      isOpen_lt (MvPolynomial.continuous_eval (ltPoly piece test)) continuous_const)
    have hSub : U ⊆ S := by
      intro y hy
      exact (hPresentation y).mpr ⟨piece, fun test ↦
        ⟨(congrArg (MvPolynomial.eval y) (hZero test)).trans (map_zero _),
          Set.mem_iInter.mp hy test⟩⟩
    have hxU : x ∈ U := Set.mem_iInter.mpr (fun test ↦ (hTest test).2)
    have hxInterior := interior_maximal hSub hOpen hxU
    rw [hInterior] at hxInterior
    exact hxInterior
  obtain ⟨test, hne⟩ := hex
  -- A nonzero equality of the occupied clause supplies a vanishing factor.
  rw [map_prod]
  have hmem : (piece, test) ∈ factors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  exact Finset.prod_eq_zero hmem (hTest test).1
