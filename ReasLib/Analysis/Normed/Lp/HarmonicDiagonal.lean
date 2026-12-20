/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import ReasLib.Analysis.Normed.Lp.Diagonal
public import ReasLib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.PSeries

/-!
# The harmonic diagonal operator on real ℓ²

The harmonic diagonal multiplies coordinate `n` by `1 / (n + 1)`. A datum
has a unique preimage exactly when multiplying its coordinates by `n + 1`
gives a square-summable sequence. The operator has dense range, but the datum
of harmonic weights lies outside that range.

Finite-rank coordinate truncations converge to the operator in norm, giving
compactness. Images of unit coordinate vectors tend to zero, and the Rayleigh
quotient has infimum zero on the unit sphere without attaining it.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

@[expose] public section

open scoped ENNReal Topology

noncomputable section

namespace RealL2

/-- The harmonic coefficient sequence `n ↦ 1 / ((n : ℝ) + 1)` as an element of `lp ... ∞`. -/
def harmonicWeights : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun n ↦ 1 / ((n : ℝ) + 1), by
    refine memℓp_infty ?_
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖(1 / ((n : ℝ) + 1) : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by nlinarith
    simpa using
      (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden)⟩

/-- The harmonic coefficient sequence has coordinate `1 / ((n : ℝ) + 1)` at `n`. -/
theorem harmonicWeights_apply (n : ℕ) :
    harmonicWeights n = 1 / ((n : ℝ) + 1) := by
  simp [harmonicWeights]

/-- The continuous linear operator on real `ℓ²` with diagonal coefficients
`1 / ((n : ℝ) + 1)`. -/
noncomputable def harmonicDiagonal :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagonal harmonicWeights

/-- The harmonic diagonal operator multiplies the `n`th coordinate by
`1 / ((n : ℝ) + 1)`. -/
theorem harmonicDiagonal_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicDiagonal f n = (1 / ((n : ℝ) + 1)) * f n := by
  simpa [harmonicDiagonal, harmonicWeights_apply] using diagonal_apply harmonicWeights f n

/-- The explicit datum `g = (1, 1 / 2, 1 / 3, ...)` as an element of real `ℓ²`. -/
def harmonicDatum : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ 1 / ((n : ℝ) + 1), by
    refine memℓp_gen ?_
    have hsAbs : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ)) :=
      (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    refine hsAbs.congr ?_
    intro n
    have hden_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hden_nonneg,
      abs_of_nonneg (div_nonneg zero_le_one hden_nonneg),
      Real.div_rpow zero_le_one hden_nonneg, Real.one_rpow]⟩

/-- The explicit datum `harmonicDatum` has coordinate `1 / ((n : ℝ) + 1)` at `n`. -/
theorem harmonicDatum_apply (n : ℕ) :
    harmonicDatum n = 1 / ((n : ℝ) + 1) := by
  simp [harmonicDatum]

/-- The basis-vector sequence `n ↦ δ_n` in real `ℓ²`. -/
def deltaSequence (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

/-- The basis-vector sequence has coordinate `1` at its index and `0` elsewhere. -/
theorem deltaSequence_apply (n j : ℕ) :
    deltaSequence n j = if j = n then 1 else 0 := by
  by_cases h : j = n
  · subst h
    rw [ite_eq_left rfl, deltaSequence, lp.single_apply_self]
  · rw [ite_eq_right h, deltaSequence]
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n 1 h

/-- The harmonic diagonal sends `deltaSequence n` to the correspondingly scaled basis vector. -/
theorem harmonicDiagonal_deltaSequence (n : ℕ) :
    harmonicDiagonal (deltaSequence n) = lp.single 2 n (1 / ((n : ℝ) + 1)) := by
  simpa [harmonicDiagonal, deltaSequence, harmonicWeights_apply] using
    diagonal_single harmonicWeights n (1 : ℝ)

/-- The harmonic diagonal is injective on real `ℓ²`, so each datum has at most one preimage. -/
theorem harmonicDiagonal_injective : Function.Injective harmonicDiagonal := by
  change Function.Injective (diagonal harmonicWeights)
  apply (diagonal_injective_iff harmonicWeights).2
  intro n
  rw [harmonicWeights_apply]
  positivity

/-- The harmonic diagonal operator on real `ℓ²` has trivial kernel. -/
theorem harmonicDiagonal_ker_eq_bot : harmonicDiagonal.ker = ⊥ :=
  LinearMap.ker_eq_bot.2 harmonicDiagonal_injective

/-- Each basis vector in `deltaSequence` has norm `1`. -/
theorem deltaSequence_norm (n : ℕ) : ‖deltaSequence n‖ = 1 := by
  have hp : 0 < (2 : ℝ≥0∞) := by norm_num
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1
  rw [lp.norm_single hp, norm_one]

/-- The image of `deltaSequence n` under the harmonic diagonal has norm
`1 / ((n : ℝ) + 1)`. -/
theorem norm_harmonicDiagonal_deltaSequence (n : ℕ) :
    ‖harmonicDiagonal (deltaSequence n)‖ = 1 / ((n : ℝ) + 1) := by
  -- Reduce to the norm of a single supported vector with coefficient `1 / (n + 1)`.
  rw [harmonicDiagonal_deltaSequence]
  have hp : 0 < (2 : ℝ≥0∞) := by norm_num
  have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  rw [lp.norm_single (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ ↦ ℝ) hp n
    (1 / ((n : ℝ) + 1) : ℝ)]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-- Every coordinate of a preimage of `harmonicDatum` under `harmonicDiagonal` equals `1`. -/
private lemma preimageOfHarmonicDatum_apply_eq_one {f : lp (fun _ : ℕ ↦ ℝ) 2}
    (hf : harmonicDiagonal f = harmonicDatum) (n : ℕ) : f n = 1 := by
  -- Compare the `n`th coordinates and cancel the nonzero diagonal factor.
  have hcoord : harmonicDiagonal f n = harmonicDatum n := by
    exact congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 => u n) hf
  have hcoord' : (1 / ((n : ℝ) + 1)) * f n = (1 / ((n : ℝ) + 1)) * 1 := by
    simpa [harmonicDiagonal_apply, harmonicDatum_apply]
      using hcoord
  have hweight : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hweight hcoord'

/-- The square-summable sequence `(1, 1 / 2, 1 / 3, ...)` lies outside the range of the harmonic
diagonal operator on real `ℓ²`. -/
theorem harmonicDatum_not_mem_range : harmonicDatum ∉ Set.range harmonicDiagonal := by
  intro hRange
  rcases hRange with ⟨f, hf⟩
  -- Any hypothetical preimage would have to be the constant-one sequence.
  have hcoord : ∀ n : ℕ, f n = 1 := fun n ↦ preimageOfHarmonicDatum_apply_eq_one hf n
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsummableNorm : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) :=
    (lp.hasSum_norm hp f).summable
  have hsummableOne : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    -- Rewrite the summable norm series to the constant series `1`.
    simpa [hcoord] using hsummableNorm
  have hfinite : (Set.univ : Set ℕ).Finite :=
    Set.Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hsummableOne
  exact Set.infinite_univ.not_finite hfinite

/-- The images of the unit coordinate vectors under the harmonic diagonal converge to zero in
real `ℓ²`. -/
theorem harmonicDiagonal_tendsto_zero_on_deltaSequence :
    Filter.Tendsto (fun n ↦ harmonicDiagonal (deltaSequence n)) Filter.atTop
      (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  -- Transport the `ℓ²` convergence question to the scalar norm sequence.
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_harmonicDiagonal_deltaSequence] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0))

/-- The sequence of unit coordinate vectors in real `ℓ²` fails to converge to zero. -/
theorem deltaSequence_not_tendsto_zero :
    ¬ Filter.Tendsto deltaSequence Filter.atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hdelta
  -- A norm-convergent-to-zero sequence would force the constant sequence `1` to converge to `0`.
  have hnorm : Filter.Tendsto (fun n ↦ ‖deltaSequence n‖) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_zero_iff_norm_tendsto_zero.1 hdelta
  have honeToZero : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [deltaSequence_norm] using hnorm
  have hone : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hcontra : (1 : ℝ) = 0 := tendsto_nhds_unique hone honeToZero
  norm_num at hcontra

/-- The reciprocal rescaling of a real `ℓ²` datum as a sequence with coordinates
`((n : ℝ) + 1) * g n`. -/
def harmonicDiagonalRescale (g : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ :=
  fun n ↦ ((n : ℝ) + 1) * g n

/-- The weighted rescaling multiplies the `n`th coordinate by `((n : ℝ) + 1)`. -/
theorem harmonicDiagonalRescale_apply (g : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicDiagonalRescale g n = ((n : ℝ) + 1) * g n :=
  by simp [harmonicDiagonalRescale]

/-- The canonical candidate solution of `harmonicDiagonal f = g` obtained by weighted
rescaling of `g`. -/
def harmonicDiagonalPreimage (g : lp (fun _ : ℕ ↦ ℝ) 2)
    (hg : Memℓp (harmonicDiagonalRescale g) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨harmonicDiagonalRescale g, hg⟩

/-- The preimage candidate has coordinates given by the weighted rescaling. -/
theorem harmonicDiagonalPreimage_apply (g : lp (fun _ : ℕ ↦ ℝ) 2)
    (hg : Memℓp (harmonicDiagonalRescale g) 2) (n : ℕ) :
    harmonicDiagonalPreimage g hg n = harmonicDiagonalRescale g n :=
  by simp [harmonicDiagonalPreimage]

/-- Rescaling the `n`th output coordinate of `harmonicDiagonal` recovers the `n`th input
coordinate. -/
theorem harmonicDiagonal_rescale_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicDiagonalRescale (harmonicDiagonal f) n = f n := by
  -- Cancel the scalar factor in `ℝ` before reattaching the coordinate `f n`.
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by
    field_simp [hne]
  rw [harmonicDiagonalRescale_apply, harmonicDiagonal_apply, ← mul_assoc, hcancel, one_mul]

/-- The weighted-rescaling preimage solves `harmonicDiagonal f = g` whenever it lies in real
`ℓ²`. -/
theorem harmonicDiagonal_preimage_spec (g : lp (fun _ : ℕ ↦ ℝ) 2)
    (hg : Memℓp (harmonicDiagonalRescale g) 2) :
    harmonicDiagonal (harmonicDiagonalPreimage g hg) = g := by
  apply lp.ext
  funext n
  -- Cancel the scalar factor in `ℝ` before reattaching the coordinate `g n`.
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcancel : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by
    field_simp [hne]
  rw [harmonicDiagonal_apply, harmonicDiagonalPreimage_apply, harmonicDiagonalRescale_apply,
    ← mul_assoc, hcancel, one_mul]

/-- The equation `harmonicDiagonal f = g` is solvable exactly when the weighted rescaling of `g`
lies in real `ℓ²`. -/
theorem harmonicDiagonal_exists_iff (g : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∃ f : lp (fun _ : ℕ ↦ ℝ) 2, harmonicDiagonal f = g) ↔
      Memℓp (harmonicDiagonalRescale g) 2 := by
  constructor
  · intro h
    rcases h with ⟨f, hf⟩
    -- Rewrite the weighted datum back to the original `ℓ²` coordinates of the witness.
    have hrescale : harmonicDiagonalRescale g = fun n ↦ f n := by
      funext n
      rw [← hf]
      exact harmonicDiagonal_rescale_apply f n
    rw [hrescale]
    exact lp.memℓp f
  · intro hg
    -- The canonical weighted-rescaling preimage is the required witness.
    exact ⟨harmonicDiagonalPreimage g hg, harmonicDiagonal_preimage_spec g hg⟩

/-- For an output `g` of the harmonic diagonal, the weighted sequence norm
`Real.sqrt (∑' n, (((n : ℝ) + 1) * g n) ^ (2 : ℕ))` equals the real `ℓ²` norm of its input. -/
theorem harmonicDiagonal_weightedNorm_eq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Real.sqrt (∑' n : ℕ, ((harmonicDiagonalRescale (harmonicDiagonal f) n) ^ (2 : ℕ))) = ‖f‖ :=
  by
  -- Replace the weighted harmonic coordinates by the original coordinates of `f`.
  calc
    Real.sqrt (∑' n : ℕ, ((harmonicDiagonalRescale (harmonicDiagonal f) n) ^ (2 : ℕ))) =
        Real.sqrt (∑' n : ℕ, (f n) ^ (2 : ℕ)) := by
          congr 1
          refine tsum_congr fun n ↦ ?_
          rw [harmonicDiagonal_rescale_apply]
    -- Invoke the standard real `ℓ²` norm formula.
    _ = ‖f‖ := by
          simpa using (norm_eq_sqrt_tsum_sq f).symm

/-- The equation `harmonicDiagonal f = g` has a unique solution exactly for
those `g : lp (fun _ : ℕ ↦ ℝ) 2` whose weighted rescaling lies in real `ℓ²`. -/
theorem harmonicDiagonal_existsUnique_iff (g : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∃! f : lp (fun _ : ℕ ↦ ℝ) 2, harmonicDiagonal f = g) ↔
      Memℓp (harmonicDiagonalRescale g) 2 := by
  constructor
  · intro h
    -- Unique solvability implies solvability, so the range criterion applies.
    exact (harmonicDiagonal_exists_iff g).1 h.exists
  · intro hg
    rcases (harmonicDiagonal_exists_iff g).2 hg with ⟨f, hf⟩
    refine ⟨f, hf, ?_⟩
    intro f' hf'
    -- Injectivity upgrades existence to uniqueness.
    exact harmonicDiagonal_injective (hf'.trans hf.symm)

/-- The harmonic coefficients truncated to indices `j < N` form a bounded sequence. -/
lemma harmonicTruncWeights_memℓp (N : ℕ) :
    Memℓp (fun j : ℕ ↦ if j < N then 1 / ((j : ℝ) + 1) else 0) ∞ := by
  -- The truncation is uniformly bounded by the original harmonic bound `1`.
  refine memℓp_infty ?_
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < N
  · have hnonneg : 0 ≤ (j : ℝ) + 1 := by
      positivity
    have hdiv : 0 ≤ (1 / ((j : ℝ) + 1) : ℝ) := div_nonneg zero_le_one hnonneg
    have hden : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      nlinarith
    have hbound : (1 / ((j : ℝ) + 1) : ℝ) ≤ 1 := by
      simpa using
        (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden)
    simpa only [ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg hdiv] using hbound
  · simp [hj]

/-- The first `N` harmonic coefficients, padded by zeros, as an
`ℓ∞` vector. -/
def harmonicTruncWeights (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun j ↦ if j < N then 1 / ((j : ℝ) + 1) else 0, harmonicTruncWeights_memℓp N⟩

/-- The prefix at cutoff `N` has coefficient `1 / (j + 1)` for `j < N` and zero elsewhere. -/
theorem harmonicTruncWeights_apply (N j : ℕ) :
    harmonicTruncWeights N j = if j < N then 1 / ((j : ℝ) + 1) else 0 := by
  simp [harmonicTruncWeights]

/-- The harmonic coefficients restricted to indices `N ≤ j` form a bounded sequence. -/
lemma harmonicTailWeights_memℓp (N : ℕ) :
    Memℓp (fun j : ℕ ↦ if N ≤ j then 1 / ((j : ℝ) + 1) else 0) ∞ := by
  -- The tail keeps the same harmonic coordinates and zeros out the initial block.
  refine memℓp_infty ?_
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : N ≤ j
  · have hnonneg : 0 ≤ (j : ℝ) + 1 := by
      positivity
    have hdiv : 0 ≤ (1 / ((j : ℝ) + 1) : ℝ) := div_nonneg zero_le_one hnonneg
    have hden : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      nlinarith
    have hbound : (1 / ((j : ℝ) + 1) : ℝ) ≤ 1 := by
      simpa using
        (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden)
    simpa only [ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg hdiv] using hbound
  · simp [hj]

/-- The harmonic coefficients from index `N` onward, padded with zeros at earlier indices,
as an `ℓ∞` vector. -/
def harmonicTailWeights (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun j ↦ if N ≤ j then 1 / ((j : ℝ) + 1) else 0, harmonicTailWeights_memℓp N⟩

/-- The tail at cutoff `N` has coefficient `1 / (j + 1)` for `N ≤ j` and zero elsewhere. -/
theorem harmonicTailWeights_apply (N j : ℕ) :
    harmonicTailWeights N j = if N ≤ j then 1 / ((j : ℝ) + 1) else 0 := by
  simp [harmonicTailWeights]

/-- The span of the first `N` coordinate vectors in real `ℓ²`. -/
def coordinateSpan (N : ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (Set.range fun i : Fin N => deltaSequence (i : ℕ))

/-- Truncating the harmonic diagonal gives a bounded finite-coordinate
diagonal operator. -/
def harmonicDiagonalTrunc (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagonal (harmonicTruncWeights N)

/-- The truncated harmonic diagonal keeps the first `N` coordinates and
zeros out the tail. -/
theorem harmonicDiagonalTrunc_apply (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    harmonicDiagonalTrunc N f j = (if j < N then 1 / ((j : ℝ) + 1) else 0) * f j := by
  simpa [harmonicDiagonalTrunc, harmonicTruncWeights_apply] using
    diagonal_apply (harmonicTruncWeights N) f j

/-- The truncated harmonic diagonal is the sum of its coordinate-basis
pieces. -/
lemma harmonicDiagonalTrunc_eq_sum_single (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    harmonicDiagonalTrunc N f =
      Finset.sum (Finset.range N)
        (fun i ↦ (((1 / ((i : ℝ) + 1)) * f i) : ℝ) • deltaSequence i) := by
  -- Compare both sides on each coordinate and isolate the unique surviving basis term.
  ext j
  by_cases hj : j < N
  · have hmem : j ∈ Finset.range N := Finset.mem_range.mpr hj
    have hsum :
        (((Finset.sum (Finset.range N)
            (fun i ↦ (((1 / ((i : ℝ) + 1)) * f i) : ℝ) • deltaSequence i)) :
          lp (fun _ : ℕ ↦ ℝ) 2) j) =
          (1 / ((j : ℝ) + 1)) * f j := by
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j hmem]
      · simp [deltaSequence_apply]
      · intro i hi hij
        simp [deltaSequence_apply, hij.symm]
    rw [harmonicDiagonalTrunc_apply]
    simpa [hj] using hsum.symm
  · have hnotmem : j ∉ Finset.range N := by
      simp [Finset.mem_range, hj]
    have hsum :
        (((Finset.sum (Finset.range N)
            (fun i ↦ (((1 / ((i : ℝ) + 1)) * f i) : ℝ) • deltaSequence i)) :
          lp (fun _ : ℕ ↦ ℝ) 2) j) = 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hij : j ≠ i := by
        intro hji
        apply hnotmem
        simpa [hji] using hi
      simp [deltaSequence_apply, hij]
    rw [harmonicDiagonalTrunc_apply]
    simpa [hj] using hsum.symm

/-- Every truncated image lies in the span of the first `N`
coordinate vectors. -/
lemma harmonicDiagonalTrunc_mem_coordinateSpan (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    harmonicDiagonalTrunc N f ∈ coordinateSpan N := by
  -- Rewrite the truncation as a finite basis sum and place each term in the span.
  rw [harmonicDiagonalTrunc_eq_sum_single]
  refine Submodule.sum_mem (coordinateSpan N) ?_
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

/-- The finite coordinate span is finite-dimensional. -/
lemma coordinateSpan_finiteDimensional (N : ℕ) :
    FiniteDimensional ℝ (coordinateSpan N) := by
  classical
  -- A span generated by finitely many coordinates is finite-dimensional.
  dsimp [coordinateSpan]
  exact
    FiniteDimensional.span_of_finite
      (K := ℝ) (V := lp (fun _ : ℕ ↦ ℝ) 2)
      (A := Set.range fun i : Fin N => deltaSequence (i : ℕ))
      (Set.finite_range fun i : Fin N => deltaSequence (i : ℕ))

/-- Each truncation has finite-dimensional range. -/
lemma harmonicDiagonalTrunc_range_finiteDimensional (N : ℕ) :
    FiniteDimensional ℝ (harmonicDiagonalTrunc N).range := by
  have hle : (harmonicDiagonalTrunc N).range ≤ coordinateSpan N := by
    rintro _ ⟨f, rfl⟩
    exact harmonicDiagonalTrunc_mem_coordinateSpan N f
  exact @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    (coordinateSpan_finiteDimensional N)

/-- Each truncation is compact because its range is finite-dimensional. -/
lemma harmonicDiagonalTrunc_isCompactOperator (N : ℕ) :
    IsCompactOperator (harmonicDiagonalTrunc N) := by
  exact ContinuousLinearMap.isCompactOperator_of_finiteDimensional_range
    (harmonicDiagonalTrunc N) (harmonicDiagonalTrunc_range_finiteDimensional N)

/-- The harmonic diagonal differs from its truncation by the tail
diagonal. -/
lemma harmonicDiagonal_sub_harmonicDiagonalTrunc_eq_tailDiagonal (N : ℕ) :
    harmonicDiagonal - harmonicDiagonalTrunc N = diagonal (harmonicTailWeights N) := by
  -- Compare the two operators coordinatewise, separating the retained block from the tail.
  ext f j
  by_cases hj : N ≤ j
  · have hlt : ¬ j < N := Nat.not_lt.mpr hj
    rw [show (harmonicDiagonal - harmonicDiagonalTrunc N) f j =
        harmonicDiagonal f j - harmonicDiagonalTrunc N f j by rfl]
    rw [harmonicDiagonal_apply, harmonicDiagonalTrunc_apply, diagonal_apply]
    simp [harmonicTailWeights_apply, hj, hlt]
  · have hlt : j < N := Nat.lt_of_not_ge hj
    rw [show (harmonicDiagonal - harmonicDiagonalTrunc N) f j =
        harmonicDiagonal f j - harmonicDiagonalTrunc N f j by rfl]
    rw [harmonicDiagonal_apply, harmonicDiagonalTrunc_apply, diagonal_apply]
    simp [harmonicTailWeights_apply, hj, hlt]

/-- Each tail coordinate is bounded by the first omitted harmonic
coefficient. -/
lemma harmonicTailWeights_norm_apply_le (N j : ℕ) :
    ‖harmonicTailWeights N j‖ ≤ 1 / ((N : ℝ) + 1) := by
  -- Split on whether the coordinate lies in the retained tail and compare reciprocal bounds.
  by_cases hj : N ≤ j
  · rw [harmonicTailWeights_apply, ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpos : 0 < (N : ℝ) + 1 := by
      positivity
    have hden : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hj
    exact one_div_le_one_div_of_le hpos hden
  · have hnonneg : 0 ≤ 1 / ((N : ℝ) + 1) := by
      positivity
    simpa [harmonicTailWeights_apply, hj] using hnonneg

/-- The `ℓ∞` norm of the harmonic tail is at most its first coefficient `1 / (N + 1)`. -/
lemma norm_harmonicTailWeights_le (N : ℕ) :
    ‖harmonicTailWeights N‖ ≤ 1 / ((N : ℝ) + 1) := by
  exact lp.norm_le_of_forall_le (by positivity) (harmonicTailWeights_norm_apply_le N)

/-- The truncation error is controlled by the first omitted harmonic
coefficient. -/
lemma norm_harmonicDiagonal_sub_harmonicDiagonalTrunc_le (N : ℕ) :
    ‖harmonicDiagonal - harmonicDiagonalTrunc N‖ ≤ 1 / ((N : ℝ) + 1) := by
  -- Rewrite the error as a tail diagonal and bound its operator norm by the tail `ℓ∞` norm.
  calc
    ‖harmonicDiagonal - harmonicDiagonalTrunc N‖ = ‖diagonal (harmonicTailWeights N)‖ := by
      rw [harmonicDiagonal_sub_harmonicDiagonalTrunc_eq_tailDiagonal N]
    _ ≤ ‖harmonicTailWeights N‖ := norm_diagonal_le (harmonicTailWeights N)
    _ ≤ 1 / ((N : ℝ) + 1) := norm_harmonicTailWeights_le N

/-- The diagonal operator on real `ℓ²` with coefficients `1 / (j + 1)` is compact. -/
theorem harmonicDiagonal_isCompactOperator : IsCompactOperator harmonicDiagonal := by
  -- The tail estimate turns the finite-rank truncations into an operator-norm approximation.
  have herror :
      Filter.Tendsto (fun N ↦ harmonicDiagonal - harmonicDiagonalTrunc N) Filter.atTop
        (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero
      (fun N ↦ norm_nonneg _)
      (fun N ↦ norm_harmonicDiagonal_sub_harmonicDiagonalTrunc_le N)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htrunc :
      Filter.Tendsto harmonicDiagonalTrunc Filter.atTop (𝓝 harmonicDiagonal) := by
    -- Reconstruct the truncations from the convergent error sequence by subtraction from the
    -- target operator.
    have hconst :
        Filter.Tendsto
          (fun _ : ℕ ↦ harmonicDiagonal) Filter.atTop (𝓝 harmonicDiagonal) := by
      exact tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using hconst.sub herror
  have hcompact :
      ∀ᶠ N in Filter.atTop, IsCompactOperator (harmonicDiagonalTrunc N) := by
    exact Filter.Eventually.of_forall (fun N ↦ harmonicDiagonalTrunc_isCompactOperator N)
  -- The compact operators are closed in operator norm.
  exact isCompactOperator_of_tendsto htrunc hcompact

/-- The Rayleigh quotient of the harmonic diagonal has infimum zero over nonzero vectors
in real `ℓ²`. Scale invariance gives the same infimum on the unit sphere. -/
theorem iInf_rayleighQuotient_harmonicDiagonal :
    (⨅ x : {f : lp (fun _ : ℕ ↦ ℝ) 2 // f ≠ 0}, harmonicDiagonal.rayleighQuotient x) = 0 := by
  -- Move to the unit sphere, where the denominator in the Rayleigh quotient is constant.
  rw [harmonicDiagonal.iInf_rayleigh_eq_iInf_rayleigh_sphere zero_lt_one]
  have hdelta_mem (n : ℕ) : deltaSequence n ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [deltaSequence_norm]
  have hNonneg :
      0 ∈ lowerBounds
        (Set.range fun x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ↦
          harmonicDiagonal.rayleighQuotient x) := by
    rintro _ ⟨x, rfl⟩
    have hxnorm : ‖((x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
        lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using x.property
    have hweight (n : ℕ) : 0 ≤ harmonicWeights n := by
      rw [harmonicWeights_apply]
      positivity
    simpa only [ContinuousLinearMap.rayleighQuotient, harmonicDiagonal, hxnorm, one_pow, div_one] using
      reApplyInnerSelf_diagonal_nonneg harmonicWeights hweight (x : lp (fun _ : ℕ ↦ ℝ) 2)
  apply le_antisymm
  · -- Basis vectors on the sphere make the Rayleigh quotient arbitrarily small.
    by_contra hgt
    have hgt' : 0 < ⨅ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        harmonicDiagonal.rayleighQuotient x := by
      exact lt_of_not_ge hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt'
    have hdelta_rayleigh :
        harmonicDiagonal.rayleighQuotient (deltaSequence n) = 1 / ((n : ℝ) + 1) := by
      have hcoordinate : harmonicDiagonal.reApplyInnerSelf (deltaSequence n) =
          1 / ((n : ℝ) + 1) :=
        (reApplyInnerSelf_diagonal_single_one harmonicWeights n).trans (harmonicWeights_apply n)
      simp only [ContinuousLinearMap.rayleighQuotient, deltaSequence_norm, one_pow, div_one,
        hcoordinate]
    have hle :
        (⨅ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, harmonicDiagonal.rayleighQuotient x) ≤
          1 / ((n : ℝ) + 1) := by
      refine ciInf_le_of_le ⟨0, hNonneg⟩ ⟨deltaSequence n, hdelta_mem n⟩ ?_
      simp [hdelta_rayleigh]
    exact (not_le_of_gt hn) hle
  · -- Every unit vector gives a nonnegative Rayleigh quotient, so the infimum is nonnegative.
    change 0 ≤ sInf (Set.range fun x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ↦
      harmonicDiagonal.rayleighQuotient x)
    exact le_csInf ⟨_, ⟨⟨deltaSequence 0, hdelta_mem 0⟩, rfl⟩⟩ hNonneg

/-- The Rayleigh quotient of the harmonic diagonal has infimum zero on the unit sphere
in real `ℓ²`. -/
theorem iInf_rayleighQuotient_harmonicDiagonal_unitSphere :
    (⨅ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      harmonicDiagonal.rayleighQuotient x) = 0 := by
  -- Transfer the already-proved nonzero-vector infimum through scale invariance.
  simpa using
    (harmonicDiagonal.iInf_rayleigh_eq_iInf_rayleigh_sphere zero_lt_one).symm.trans
      iInf_rayleighQuotient_harmonicDiagonal

/-- The quadratic form of the harmonic diagonal has no minimizer on the unit sphere
in real `ℓ²`. -/
theorem harmonicDiagonal_not_exists_isMinOn_unitSphere :
    ¬ ∃ f : lp (fun _ : ℕ ↦ ℝ) 2,
        f ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
          IsMinOn harmonicDiagonal.reApplyInnerSelf
            (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) f := by
  intro h
  rcases h with ⟨f, hf_sphere, hf_min⟩
  -- A unit vector is nonzero, so the minimizer theorem for self-adjoint operators applies.
  have hf_ne : f ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨f, hf_sphere⟩
  have hf_norm : ‖f‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hf_sphere
  have hf_min' :
      IsMinOn harmonicDiagonal.reApplyInnerSelf
        (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) ‖f‖) f := by
    simpa [hf_norm] using hf_min
  have hSelfAdjoint : IsSelfAdjoint harmonicDiagonal := isSelfAdjoint_diagonal harmonicWeights
  have hEigen := hSelfAdjoint.hasEigenvector_of_isMinOn hf_ne hf_min'
  have hker : f ∈ harmonicDiagonal.ker := by
    rw [LinearMap.mem_ker]
    simpa [iInf_rayleighQuotient_harmonicDiagonal] using hEigen.apply_eq_smul
  have hf_zero : f = 0 := by
    simpa [harmonicDiagonal_ker_eq_bot] using hker
  exact hf_ne hf_zero

/-- The range of the harmonic diagonal is dense in real `ℓ²`. -/
theorem denseRange_harmonicDiagonal : DenseRange harmonicDiagonal := by
  -- Reduce dense range to showing that the closure of the range is the whole space.
  rw [denseRange_iff_closure_range]
  have hclosure : harmonicDiagonal.range.topologicalClosure = ⊤ := by
    exact (Submodule.topologicalClosure_eq_top_iff (K := harmonicDiagonal.range)).2
      ((ContinuousLinearMap.IsStarNormal.orthogonal_range
        (isSelfAdjoint_diagonal harmonicWeights).isStarNormal).trans
        harmonicDiagonal_ker_eq_bot)
  have hclosureSet :
      (harmonicDiagonal.range.topologicalClosure : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ := by
    simpa [Submodule.topologicalClosure_coe] using
      congrArg
        (fun S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) => (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)))
        hclosure
  -- Convert the submodule closure statement back to the set-theoretic `DenseRange` formulation.
  change closure (Set.range harmonicDiagonal.toLinearMap) = Set.univ
  simpa only [Submodule.topologicalClosure_coe, LinearMap.coe_range] using hclosureSet

end RealL2
