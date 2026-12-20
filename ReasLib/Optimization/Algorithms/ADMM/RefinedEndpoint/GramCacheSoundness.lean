/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramCacheCorrectness
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramCacheValidation
import Mathlib.Tactic.IntervalCases

/-!
# Agreement of cached and direct Gram intervals

The cached interval equals the interval computed by the Fourier sum for each of
the four ordered pairs of vertex types and all 1024 cyclic lags. The equality
extends to all flattened vertex indices by reducing the lag modulo 1024, and
then to pairings of integer-weighted sparse vectors by summing entrywise.
-/

public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

/-- The cached and direct integer Gram numerator intervals agree for every ordered pair
of Boolean flags and every lag in `Fin 1024`. -/
theorem cachedGramNumerator_eq_gramNumerator (a b : Bool) (d : Fin 1024) :
    cachedGramNumerator a b d = gramNumerator a b d := by
  cases a with
  | false =>
    cases b with
    | false =>
      have hdiv : d.val / 64 < 16 := by omega
      interval_cases hq : d.val / 64
      · have h := cachedGramNumerator_eq_ff0 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 0 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff1 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 64 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff2 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 128 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff3 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 192 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff4 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 256 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff5 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 320 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff6 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 384 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff7 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 448 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff8 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 512 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff9 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 576 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff10 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 640 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff11 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 704 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff12 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 768 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ff13 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 832 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := gramCacheFF14 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 896 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := gramCacheFF15 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 960 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
    | true =>
      have hdiv : d.val / 64 < 16 := by omega
      interval_cases hq : d.val / 64
      · have h := cachedGramNumerator_eq_ft0 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 0 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft1 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 64 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft2 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 128 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft3 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 192 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft4 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 256 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft5 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 320 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft6 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 384 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft7 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 448 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft8 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 512 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft9 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 576 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft10 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 640 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft11 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 704 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft12 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 768 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft13 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 832 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft14 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 896 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_ft15 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 960 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
  | true =>
    cases b with
    | false =>
      have hdiv : d.val / 64 < 16 := by omega
      interval_cases hq : d.val / 64
      · have h := cachedGramNumerator_eq_tf0 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 0 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf1 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 64 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf2 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 128 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf3 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 192 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf4 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 256 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf5 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 320 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf6 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 384 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf7 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 448 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf8 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 512 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf9 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 576 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf10 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 640 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf11 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 704 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf12 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 768 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf13 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 832 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := _root_.ConsensusADMM.RefinedEndpoint.Certificate.cachedGramNumerator_eq_tf14 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 896 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tf15 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 960 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
    | true =>
      have hdiv : d.val / 64 < 16 := by omega
      interval_cases hq : d.val / 64
      · have h := cachedGramNumerator_eq_tt0 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 0 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt1 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 64 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt2 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 128 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt3 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 192 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt4 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 256 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt5 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 320 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt6 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 384 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt7 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 448 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt8 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 512 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt9 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 576 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt10 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 640 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt11 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 704 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt12 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 768 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt13 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 832 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt14 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 896 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h
      · have h := cachedGramNumerator_eq_tt15 ⟨d.val % 64, Nat.mod_lt _ (by decide)⟩
        have he : 960 + d.val % 64 = d.val := by omega
        simpa only [Fin.val_mk, he] using h

/-- The cached and direct Gram entry numerator intervals agree at every pair of
natural-number indices. -/
theorem cachedGramEntryNumerator_eq_gramEntryNumerator (i j : ℕ) :
    cachedGramEntryNumerator i j = gramEntryNumerator i j := by
  exact cachedGramNumerator_eq_gramNumerator _ _ ⟨_, Nat.mod_lt _ (by decide)⟩

/-- The cached and direct Gram pairing numerator intervals agree for every pair of
sparse lists. -/
theorem cachedPairNumerator_eq_pairNumerator (A B : SparseVector) :
    cachedPairNumerator A B = pairNumerator A B := by
  simp only [cachedPairNumerator, pairNumerator, cachedGramEntryNumerator_eq_gramEntryNumerator]

end ConsensusADMM.RefinedEndpoint.Certificate
