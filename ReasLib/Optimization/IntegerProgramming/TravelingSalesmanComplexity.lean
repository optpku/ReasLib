module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Polynomial.BoundedByNat
public import ReasLib.Optimization.IntegerProgramming.TravelingSalesmanPolytope
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCount
import ReasLib.Optimization.IntegerProgramming.SubtourFacetCount
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size of traveling salesman polytope descriptions

Any exact linear inequality description of the traveling salesman polytope
in its original edge coordinates must have at least as many rows as the
polytope has facets. Subtour facets give a lower bound that grows faster than
every polynomial in the number of vertices, ruling out a polynomial-size
family of such systems.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.7.
-/

open Filter Asymptotics
open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace TravelingSalesmanPolytope

/-- Any polynomial bound on the row count is eventually dominated by
`4 ^ k` along odd input sizes `2 * k + 1`. -/
private lemma natPolynomial_mulEvalOdd_lt_fourPow (p : Polynomial ℕ) :
    ∃ k : ℕ, 4 ≤ k ∧ k * p.eval (2 * k + 1) < 4 ^ k := by
  let P : Polynomial ℝ := p.map (Nat.castRingHom ℝ)
  have hdeg :
      P.degree ≤ (((Polynomial.X : Polynomial ℝ) ^ (P.natDegree + 1)).degree) := by
    -- Compare the lifted polynomial against one higher monomial degree so the later factor `k`
    -- is absorbed into the same asymptotic bound.
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_le_of_natDegree_le (Nat.le_succ _)
  have hpolyBigO :
      P.eval =O[atTop] fun x : ℝ ↦ x ^ (P.natDegree + 1) := by
    simpa using
      (Polynomial.isBigO_atTop_of_degree_le P
        (((Polynomial.X : Polynomial ℝ) ^ (P.natDegree + 1))) hdeg)
  obtain ⟨C, hCpos, hCbound⟩ := hpolyBigO.exists_pos
  have htNat : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop := by
    -- The odd-size specialization still tends to infinity.
    refine tendsto_atTop.2 ?_
    intro n
    exact Filter.eventually_atTop.2 ⟨n, fun k hk ↦ by omega⟩
  have htOdd : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htNat
  have hboundOdd :
      Asymptotics.IsBigOWith C atTop
        (fun k : ℕ ↦ P.eval ((2 * k + 1 : ℕ) : ℝ))
        (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℝ) ^ (P.natDegree + 1))) :=
    hCbound.comp_tendsto htOdd
  have hpowLittle :
      (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℝ) ^ (P.natDegree + 2))) =o[atTop]
        (fun k : ℕ ↦ Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) ) := by
    -- Exponential growth beats any fixed power, so the extra factor `k` can be absorbed.
    let hpowBase :=
      isLittleO_pow_exp_pos_mul_atTop (P.natDegree + 2) (by positivity : 0 < Real.log 2)
    simpa [Function.comp_def] using hpowBase.comp_tendsto htOdd
  have hpowSmall :
      Asymptotics.IsBigOWith ((4 * C)⁻¹) atTop
        (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℝ) ^ (P.natDegree + 2)))
        (fun k : ℕ ↦ Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) ) :=
    hpowLittle.def' (by positivity)
  have hEventually :
      ∀ᶠ k : ℕ in atTop,
        4 ≤ k ∧ ((k * p.eval (2 * k + 1) : ℕ) : ℝ) < (4 : ℝ) ^ k := by
    filter_upwards
      [eventually_ge_atTop 4, hboundOdd.bound, hpowSmall.bound] with k hk4 hkBig hkSmall
    let x : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]
      positivity
    have hx_ge_k : (k : ℝ) ≤ x := by
      have hnat : k ≤ 2 * k + 1 := by omega
      dsimp [x]
      exact_mod_cast hnat
    have hEvalCast : P.eval x = (p.eval (2 * k + 1) : ℕ) := by
      change
        Polynomial.eval ((Nat.castRingHom ℝ) (2 * k + 1))
            (Polynomial.map (Nat.castRingHom ℝ) p) =
          (Nat.castRingHom ℝ) (Polynomial.eval (2 * k + 1) p)
      simpa using Polynomial.eval_map_apply (Nat.castRingHom ℝ) (2 * k + 1)
    have hEvalNonneg : 0 ≤ P.eval x := by
      rw [hEvalCast]
      positivity
    have hpolyLe : P.eval x ≤ C * x ^ (P.natDegree + 1) := by
      have hnorm :
          ‖P.eval x‖ ≤ C * ‖x ^ (P.natDegree + 1)‖ := by
        simpa [x] using hkBig
      have habs :
          |P.eval x| ≤ C * x ^ (P.natDegree + 1) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hx_nonneg, hCpos.le] using hnorm
      rwa [abs_of_nonneg hEvalNonneg] at habs
    have hleftLe : ((k * p.eval (2 * k + 1) : ℕ) : ℝ) ≤ C * x ^ (P.natDegree + 2) := by
      calc
        ((k * p.eval (2 * k + 1) : ℕ) : ℝ) = (k : ℝ) * P.eval x := by
          rw [Nat.cast_mul, hEvalCast]
        _ ≤ x * (C * x ^ (P.natDegree + 1)) := by
          gcongr
        _ = C * x ^ (P.natDegree + 2) := by
          rw [pow_succ']
          ring
    have hsmallLe :
        C * x ^ (P.natDegree + 2) ≤ (1 / 4 : ℝ) *
          Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) := by
      have hxpow :
          x ^ (P.natDegree + 2) ≤ (4 * C)⁻¹ *
            Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) := by
        simpa
          [x, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * k + 1)]
          using hkSmall
      have hCnonneg : 0 ≤ C := le_of_lt hCpos
      calc
        C * x ^ (P.natDegree + 2)
            ≤ C * ((4 * C)⁻¹ * Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ)))) := by
              gcongr
        _ = (1 / 4 : ℝ) * Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) := by
              field_simp [hCpos.ne']
    have hExpEq :
        Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ (2 * k + 1) := by
      rw [Real.exp_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast]
    have hpowEq : (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) * (4 : ℝ) ^ k := by
      rw [pow_succ', pow_mul]
      ring
    have hstrict : C * x ^ (P.natDegree + 2) < (4 : ℝ) ^ k := by
      have hpowPos : (0 : ℝ) < (4 : ℝ) ^ k := by
        positivity
      calc
        C * x ^ (P.natDegree + 2)
            ≤ (1 / 4 : ℝ) * Real.exp (Real.log 2 * (((2 * k + 1 : ℕ) : ℝ))) := hsmallLe
        _ = (1 / 2 : ℝ) * (4 : ℝ) ^ k := by rw [hExpEq, hpowEq]
        _ < (4 : ℝ) ^ k := by
              nlinarith
    exact ⟨hk4, lt_of_le_of_lt hleftLe hstrict⟩
  rw [eventually_atTop] at hEventually
  rcases hEventually with ⟨k, hkAll⟩
  have hkPair := hkAll k le_rfl
  refine ⟨k, hkPair.1, ?_⟩
  have hkCast : ((k * p.eval (2 * k + 1) : ℕ) : ℝ) < (4 : ℝ) ^ k := hkPair.2
  norm_num at hkCast
  exact_mod_cast hkCast

/-- No single natural-coefficient polynomial bounds the row counts of a family of exact real
matrix inequality descriptions of the traveling salesman polytopes in canonical `Fin` edge
coordinates for every `n ≥ 3`. -/
theorem no_polynomial_size_linear_system :
    ¬ ∃ (m : ℕ → ℕ)
        (A : ∀ n, Matrix (Fin (m n)) (Fin (Fintype.card (complete_graph_edges n))) ℝ)
        (b : ∀ n, Fin (m n) → ℝ),
          m.PolynomiallyBoundedByNat id ∧
            ∀ n, 3 ≤ n →
              reindexed n = primal_feasible_region (A n) (b n) := by
  intro hsystem
  rcases hsystem with ⟨m, A, b, hm_poly, hdesc⟩
  have hrowBound :
      ∀ n, 3 ≤ n →
        {F : Set (Fin (Fintype.card (complete_graph_edges n)) → ℝ) |
            IsFacetOf (reindexed n) F}.ncard ≤ m n := by
    intro n hn
    have h_nonempty : (reindexed n).Nonempty :=
      reindexed_nonempty n
    have hpoly_nonempty : (primal_feasible_region (A n) (b n)).Nonempty := by
      -- Rewrite the exact description to inherit nonemptiness from the reindexed TSP polytope.
      simpa [hdesc n hn] using h_nonempty
    -- Apply the generic facet-count bound to the exact matrix presentation at size `n`.
    simpa [hdesc n hn] using
      MatrixPolyhedron.facetCount_le_rowCount (A n) (b n) hpoly_nonempty
  rcases (Function.polynomiallyBoundedByNat_iff).1 hm_poly with ⟨p, hp⟩
  rcases natPolynomial_mulEvalOdd_lt_fourPow p with ⟨k, hk4, hkGrow⟩
  have hk2 : 2 ≤ k := by omega
  have hfacetLower :
      Nat.centralBinom k ≤
        {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
            IsFacetOf (reindexed (2 * k + 1)) F}.ncard :=
    centralBinom_le_facetCount k hk2
  have hfacetUpper :
      {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
          IsFacetOf (reindexed (2 * k + 1)) F}.ncard ≤
        m (2 * k + 1) :=
    hrowBound (2 * k + 1) (by omega)
  have hmEval : m (2 * k + 1) ≤ p.eval (2 * k + 1) :=
    hp (2 * k + 1)
  have hlower :
      4 ^ k <
        k *
          {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
              IsFacetOf (reindexed (2 * k + 1)) F}.ncard := by
    -- The central-binomial family already gives exponentially many facet candidates at odd sizes.
    exact lt_of_lt_of_le
      (Nat.four_pow_lt_mul_centralBinom k hk4)
      (Nat.mul_le_mul_left k hfacetLower)
  have hupper :
      k *
          {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
              IsFacetOf (reindexed (2 * k + 1)) F}.ncard ≤
        k * p.eval (2 * k + 1) := by
    -- The row-count upper bound transports directly through the polynomial witness for `m`.
    exact le_trans (Nat.mul_le_mul_left k hfacetUpper) (Nat.mul_le_mul_left k hmEval)
  have hcontr : 4 ^ k < 4 ^ k := by
    exact lt_of_lt_of_le hlower (le_trans hupper (le_of_lt hkGrow))
  exact Nat.lt_irrefl _ hcontr

end TravelingSalesmanPolytope
