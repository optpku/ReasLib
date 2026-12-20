/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.Sparsity
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Piecewise
import Mathlib.Data.Fintype.Powerset

/-!
# Semialgebraicity of the Hamming norm

For a real vector with finitely many coordinates, the Hamming norm counts
its nonzero entries. Its graph is a finite union indexed by the sets of
coordinates that vanish. Each piece imposes zero equalities on those
coordinates and strict positivity of the squares of the other coordinates.
On that piece the count is the number of coordinates minus the size of the
zero set.
-/

public section

universe u

open MvPolynomial

/-- The zero-pattern test with squared coordinates records exactly
which coordinates vanish. -/
private lemma squaredZeroPattern_iff {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (zeros : Finset ι) :
    (∀ i, if i ∈ zeros then x i = 0 else 0 < MvPolynomial.eval x (X i ^ 2)) ↔
      ∀ i, x i = 0 ↔ i ∈ zeros := by
  classical
  -- A square is strictly positive exactly at a nonzero coordinate.
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ zeros
  · simp only [hi, ite_true, iff_true]
  · simp only [hi, ite_false, iff_false, map_pow, eval_X, sq_pos_iff]

/-- The real-valued count of nonzero coordinates is semialgebraic. -/
theorem Function.isSemialgebraic_hammingNorm {ι : Type u} [Fintype ι] :
    Function.isSemialgebraic (fun point : ι → ℝ ↦ ((hammingNorm point : ℝ) : WithTop ℝ)) := by
  classical
  -- On each exact zero pattern, use the constant polynomial for the remaining count.
  refine Function.isSemialgebraic_of_zeroPatterns id (fun i ↦ X i ^ 2)
    (fun zeros : Finset ι ↦ C ((Fintype.card ι - zeros.card : ℕ) : ℝ)) ?_
  intro x r
  simp only [WithTop.coe_eq_coe, id_eq, eval_C]
  constructor
  · intro hr
    have hzeros (i : ι) : x i = 0 ↔ i ∈ Finset.univ.filter (fun j ↦ x j = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.univ.filter (fun j ↦ x j = 0), (squaredZeroPattern_iff x _).mpr hzeros, ?_⟩
    rw [← hammingNorm_eq_card_sub_card_zeros x _ hzeros]
    exact hr.symm
  · rintro ⟨zeros, hpattern, hr⟩
    have hzeros := (squaredZeroPattern_iff x zeros).mp hpattern
    rw [hammingNorm_eq_card_sub_card_zeros x zeros hzeros, hr]

/-- The graph of the count is a finite union indexed by the sets of zero
coordinates. Each piece has constant output `Fintype.card ι - zeros.card`. -/
theorem Function.finiteGraph_hammingNorm {ι : Type u} [Fintype ι] :
    Function.finiteGraph (fun point : ι → ℝ ↦ ((hammingNorm point : ℝ) : WithTop ℝ)) =
      ⋃ zeros : Finset ι, {point : Option ι → ℝ |
        (∀ i, point (some i) = 0 ↔ i ∈ zeros) ∧
          point none = ((Fintype.card ι - zeros.card : ℕ) : ℝ)} := by
  classical
  -- The zero filter of the input is the index of its graph piece.
  ext point
  simp only [mem_finiteGraph, WithTop.coe_eq_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hr
    have hzeros (i : ι) : (point ∘ some) i = 0 ↔
        i ∈ Finset.univ.filter (fun j ↦ point (some j) = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    refine ⟨_, hzeros, ?_⟩
    rw [← hammingNorm_eq_card_sub_card_zeros (point ∘ some) _ hzeros]
    exact hr.symm
  · rintro ⟨zeros, hzeros, hr⟩
    rw [hammingNorm_eq_card_sub_card_zeros (point ∘ some) zeros hzeros, hr]
