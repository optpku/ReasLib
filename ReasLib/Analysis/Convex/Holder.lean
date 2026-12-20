/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# From local to global Hölder bounds on intervals

On a convex subset of the real line with pairwise distances bounded
by T, a Hölder bound at distances at most ε > 0 extends to all
pairs. For exponent γ in (0, 1], subdividing a segment into equal
pieces gives the global constant by multiplying the local constant
by ⌈T / ε⌉ to the power 1 − γ.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open scoped BigOperators NNReal ENNReal

/-- Dividing the real segment from `s` to `t` into `n > 0` equal affine steps gives
distance `dist s t / n` between the points with coefficients `k / n` and `(k + 1) / n`. -/
private lemma subdivisionStepDist
    {s t : ℝ} {n k : ℕ} (hn : 0 < n) :
    dist (AffineMap.lineMap s t ((k : ℝ) / n))
      (AffineMap.lineMap s t (((k + 1 : ℕ) : ℝ) / n)) = dist s t / n := by
  -- Proof comment: `dist_lineMap_lineMap` reduces the geometric step size to the scalar gap
  -- between consecutive coefficients, and that gap is exactly `1 / n`.
  rw [dist_lineMap_lineMap]
  have hsub : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by
    norm_num [Nat.cast_add]
  have hcoeff_eq : (((k + 1 : ℕ) : ℝ) / n) - (k : ℝ) / n = 1 / n := by
    calc
      (((k + 1 : ℕ) : ℝ) / n) - (k : ℝ) / n = ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) / n) := by ring
      _ = 1 / n := by rw [hsub]
  have hcoeff : dist (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) = 1 / n := by
    rw [Real.dist_eq, abs_of_nonneg]
    · exact hcoeff_eq
    · rw [hcoeff_eq]
      positivity
  rw [dist_comm ((k : ℝ) / n), hcoeff]
  ring

variable {I : Set ℝ} {f : I → ℝ} {γ : Set.Ioc (0 : ℝ≥0) 1} {Cε : ℝ≥0} {ε T : ℝ}

/-- On a convex real set whose pairwise distances are bounded by `T`, a Hölder estimate
of exponent `γ ∈ (0, 1]` and constant `Cε` for distances at most `ε > 0` extends to all
pairs with constant `Cε * ⌈T / ε⌉₊ ^ (1 - γ)`. -/
theorem HolderWith.of_small_scale_on_interval
    (hI : Convex ℝ I)
    (hT : ∀ s t : I, dist s t ≤ T)
    (hε : 0 < ε)
    (hsmall :
      ∀ s t : I, dist s t ≤ ε → dist (f t) (f s) ≤ Cε * dist s t ^ (γ : ℝ)) :
    HolderWith (Cε * (Nat.ceil (T / ε) : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)) γ f := by
  let n : ℕ := Nat.ceil (T / ε)
  by_cases hn0 : n = 0
  · intro s t
    -- Proof comment: `n = 0` forces `T ≤ 0`, so the interval has zero diameter and every pair of
    -- subtype points coincides.
    have hTnonpos : T ≤ 0 := by
      have hdiv_nonpos : T / ε ≤ 0 := Nat.ceil_eq_zero.mp hn0
      rcases (div_nonpos_iff.1 hdiv_nonpos) with h | h
      · exact (not_le_of_gt hε h.2).elim
      · exact h.1
    have hdist_zero : dist s t = 0 := le_antisymm ((hT s t).trans hTnonpos) dist_nonneg
    have hst : s = t := dist_eq_zero.1 hdist_zero
    rw [hst, edist_self]
    exact zero_le
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    intro s t
    have hcoeff_mem : ∀ k : ℕ, min ((k : ℝ) / n) 1 ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      constructor
      · positivity
      · exact min_le_right _ _
    have hsubdiv_mem :
        ∀ k : ℕ, AffineMap.lineMap (s : ℝ) (t : ℝ) (min ((k : ℝ) / n) 1) ∈ I := by
      intro k
      exact hI.lineMap_mem s.2 t.2 (hcoeff_mem k)
    let u : ℕ → I := fun k =>
      ⟨AffineMap.lineMap (s : ℝ) (t : ℝ) (min ((k : ℝ) / n) 1), hsubdiv_mem k⟩
    have hnR : 0 < (n : ℝ) := by
      exact_mod_cast hn
    have hcoeff_le_one : ∀ {k : ℕ}, k ≤ n → (k : ℝ) / n ≤ 1 := by
      intro k hk
      have hkR : (k : ℝ) ≤ n := by
        exact_mod_cast hk
      exact (div_le_iff₀ hnR).2 <| by simpa [one_mul] using hkR
    have hu_zero : u 0 = s := by
      ext
      simp [u]
    have hu_last : u n = t := by
      ext
      simp [u, Nat.cast_ne_zero.mpr hn.ne']
    have hstep_eq : ∀ {k : ℕ}, k < n → dist (u k) (u (k + 1)) = dist s t / n := by
      intro k hk
      -- Proof comment: for indices below `n`, the capped coefficients are genuine consecutive
      -- fractions `k / n` and `(k + 1) / n`, so the subdivision step size is uniform.
      have hk_le_one : (k : ℝ) / n ≤ 1 := hcoeff_le_one (Nat.le_of_lt hk)
      have hk_succ_le_one : (((k : ℝ) + 1) / n) ≤ 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff_le_one (Nat.succ_le_of_lt hk)
      have hk_eq : min ((k : ℝ) / n) 1 = (k : ℝ) / n := min_eq_left hk_le_one
      have hk_succ_eq : min (((k : ℝ) + 1) / n) 1 = ((k : ℝ) + 1) / n := min_eq_left hk_succ_le_one
      have hdist_subdiv :
          dist (u k) (u (k + 1))
            = dist (AffineMap.lineMap (s : ℝ) (t : ℝ) ((k : ℝ) / n))
                (AffineMap.lineMap (s : ℝ) (t : ℝ) (((k + 1 : ℕ) : ℝ) / n)) := by
          simp only [u, Subtype.dist_eq, hk_eq, hk_succ_eq, Nat.cast_add, Nat.cast_one]
      rw [hdist_subdiv]
      exact subdivisionStepDist (s := (s : ℝ)) (t := (t : ℝ)) (n := n) (k := k) hn
    have hstep_le_global : dist s t / n ≤ ε := by
      have hceil : T / ε ≤ n := by
        exact_mod_cast Nat.le_ceil (T / ε)
      have hTdiv : T / n ≤ ε := by
        have hmul : T ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 hceil
        exact (div_le_iff₀ hnR).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have hdist_div : dist s t / n ≤ T / n := by
        gcongr
        exact hT s t
      exact hdist_div.trans hTdiv
    have hstep_le : ∀ {k : ℕ}, k < n → dist (u k) (u (k + 1)) ≤ ε := by
      intro k hk
      simpa [hstep_eq hk] using hstep_le_global
    have hchain :
        dist (f (u 0)) (f (u n)) ≤
          ∑ i ∈ Finset.range n, (Cε : ℝ) * (dist s t / n) ^ (γ : ℝ) := by
      -- Proof comment: sum the identical small-scale Hölder estimates along the affine
      -- subdivision chain.
      refine dist_le_range_sum_of_dist_le (f := fun k ↦ f (u k)) n ?_
      intro k hk
      simpa [dist_comm, hstep_eq hk] using hsmall (u k) (u (k + 1)) (hstep_le hk)
    have hsum :
        ∑ i ∈ Finset.range n, (Cε : ℝ) * (dist s t / n) ^ (γ : ℝ) =
          ((Cε * (n : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)) : ℝ) * dist s t ^ (γ : ℝ) := by
      -- Proof comment: every summand is the same, and the resulting scalar factor is exactly
      -- `n^(1 - γ)` after rewriting the power of `dist s t / n`.
      calc
        ∑ i ∈ Finset.range n, (Cε : ℝ) * (dist s t / n) ^ (γ : ℝ)
            = (n : ℝ) * ((Cε : ℝ) * (dist s t / n) ^ (γ : ℝ)) := by
              simp
        _ = (Cε : ℝ) * ((n : ℝ) * (dist s t / n) ^ (γ : ℝ)) := by
              ring
        _ = (Cε : ℝ) * ((n : ℝ) ^ (1 - (γ : ℝ)) * dist s t ^ (γ : ℝ)) := by
              congr 1
              calc
                (n : ℝ) * (dist s t / n) ^ (γ : ℝ)
                    = (n : ℝ) * (dist s t ^ (γ : ℝ) / (n : ℝ) ^ (γ : ℝ)) := by
                        rw [Real.div_rpow dist_nonneg hnR.le]
                _ = ((n : ℝ) / (n : ℝ) ^ (γ : ℝ)) * dist s t ^ (γ : ℝ) := by
                      ring
                _ = (n : ℝ) ^ (1 - (γ : ℝ)) * dist s t ^ (γ : ℝ) := by
                      rw [Real.rpow_sub hnR 1 (γ : ℝ), Real.rpow_one]
        _ = ((Cε * (n : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)) : ℝ) * dist s t ^ (γ : ℝ) := by
              simp [mul_left_comm, mul_comm]
    have hreal :
        dist (f s) (f t) ≤
          ((Cε * (n : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)) : ℝ) * dist s t ^ (γ : ℝ) := by
      calc
        dist (f s) (f t) = dist (f (u 0)) (f (u n)) := by
          simp [hu_zero, hu_last]
        _ ≤ ∑ i ∈ Finset.range n, (Cε : ℝ) * (dist s t / n) ^ (γ : ℝ) := hchain
        _ = ((Cε * (n : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)) : ℝ) * dist s t ^ (γ : ℝ) := hsum
    -- Cast the entire subdivision constant as a single nonnegative real.
    let c : ℝ≥0 := Cε * (n : ℝ≥0) ^ (1 - (γ : ℝ≥0) : ℝ)
    let A : ENNReal := c
    have hc_nonneg : 0 ≤ (c : ℝ) := by
      positivity
    have hcENN : ENNReal.ofReal (c : ℝ) = A := by
      simpa [A, c] using (ENNReal.ofReal_coe_nnreal (p := c))
    have hdistPow :
        ENNReal.ofReal (dist s t ^ (γ : ℝ)) = ENNReal.ofReal (dist s t) ^ (γ : ℝ) := by
      exact (ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.2.1.le).symm
    have hENN :
        edist (f s) (f t) ≤ A * edist s t ^ (γ : ℝ) := by
      rw [edist_dist, edist_dist]
      -- Proof comment: map the real estimate into `ENNReal`, split the product once, cast the
      -- bundled constant directly, and rewrite the distance power to the `edist` form.
      calc
        ENNReal.ofReal (dist (f s) (f t))
            ≤ ENNReal.ofReal ((c : ℝ) * dist s t ^ (γ : ℝ)) := by
              simpa [c] using ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (dist s t ^ (γ : ℝ)) := by
              rw [ENNReal.ofReal_mul hc_nonneg]
        _ = A * ENNReal.ofReal (dist s t ^ (γ : ℝ)) := by
              rw [hcENN]
        _ = A * ENNReal.ofReal (dist s t) ^ (γ : ℝ) := by
              rw [hdistPow]
    simpa [n, A, c] using hENN
