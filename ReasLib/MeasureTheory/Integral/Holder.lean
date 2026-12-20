/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Holder.Weighted
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Moments.Variance

/-!
# Hölder's inequality and bounded test functions

For real functions in conjugate `Lᵖ` and `Lᑫ` spaces, the absolute
product is integrable, and its integral is bounded by the product of
the two norms. On a probability space, integrability of products
against bounded measurable tests and a uniform pairing bound in
their `Lᑫ` norm characterize membership in `Lᵖ`. The converse
uses signed truncations of the corresponding power of the function.

The module also gives second-moment bounds for the integral and
the expected norm of bounded continuous complex functions.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For `p > 1`, the absolute product of real-valued functions in `L^p(μ)` and
`L^{p*}(μ)` is integrable, where `p* = Real.conjExponent p`. -/
theorem MemLp.integrable_abs_mul
    {p : ℝ} (hp : 1 < p) {x y : Ω → ℝ}
    (hx : MemLp x (ENNReal.ofReal p) μ)
    (hy : MemLp y (ENNReal.ofReal (Real.conjExponent p)) μ) :
    Integrable (fun ω ↦ |x ω * y ω|) μ := by
  have hxy := @MemLp.integrable_mul _ _ _ _ _ _ _ _ _ hx hy
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  simpa [Pi.mul_apply] using hxy.abs

/-- Hölder's inequality for real-valued functions in `L^p(μ)` and `L^{p*}(μ)`.
For `p > 1` and `p* = Real.conjExponent p`, the integral of the absolute product is
bounded by the product of the corresponding `L^p` and `L^{p*}` seminorms. -/
theorem integral_abs_mul_le_Lp_mul_Lq
    {p : ℝ} (hp : 1 < p) {x y : Ω → ℝ}
    (hx : MemLp x (ENNReal.ofReal p) μ)
    (hy : MemLp y (ENNReal.ofReal (Real.conjExponent p)) μ) :
    ∫ ω, |x ω * y ω| ∂μ
      ≤ (∫ ω, |x ω| ^ p ∂μ) ^ (1 / p) *
          (∫ ω, |y ω| ^ Real.conjExponent p ∂μ) ^ (1 / Real.conjExponent p) := by
  simpa [Real.norm_eq_abs, abs_mul] using
    integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.conjExponent hp) hx hy

open scoped ENNReal

/-- The signed cutoff of a real function `X` clips `|X|` at `n`, raises it to
`p - 1`, and multiplies by `1` where `X ≥ 0` and by `-1` elsewhere. -/
@[expose] noncomputable def cutoffSignedPower (p : ℝ) (X : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (if 0 ≤ X ω then (1 : ℝ) else -1) * (min |X ω| (n : ℝ)) ^ (p - 1)

/-- The truncated `p`-power of a real function `X` clips its absolute value at `n`
and raises the result to `p`. -/
@[expose] noncomputable def cutoffPower (p : ℝ) (X : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (min |X ω| (n : ℝ)) ^ p

/-- For a measurable real function `X` and `p > 1`, the signed power cutoff is
measurable and its absolute value is bounded globally by a nonnegative constant. -/
lemma cutoffSignedPower_measurable_bound {p : ℝ} (hp : 1 < p) {X : Ω → ℝ} (hX : Measurable X)
    (n : ℕ) :
    Measurable (cutoffSignedPower p X n) ∧
      ∃ M : NNReal, ∀ ω, |cutoffSignedPower p X n ω| ≤ M := by
  -- The cutoff splits into a measurable sign factor and a measurable truncated power.
  have hsign : Measurable fun ω => if 0 ≤ X ω then (1 : ℝ) else -1 := by
    refine measurable_const.piecewise (hX measurableSet_Ici) measurable_const
  have hpow : Measurable fun ω => (min |X ω| (n : ℝ)) ^ (p - 1) := by
    exact (hX.abs.min measurable_const).pow_const _
  refine ⟨hsign.mul hpow, ?_⟩
  refine ⟨⟨(n : ℝ) ^ (p - 1), Real.rpow_nonneg (Nat.cast_nonneg n) _⟩, ?_⟩
  intro ω
  have hmin_nonneg : 0 ≤ min |X ω| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
  have hmin_le : min |X ω| (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
  have habs_sign : |if 0 ≤ X ω then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> norm_num
  -- The bound comes from monotonicity of `rpow` on the nonnegative cutoff.
  calc
    |cutoffSignedPower p X n ω|
        = (min |X ω| (n : ℝ)) ^ (p - 1) := by
          by_cases hω : 0 ≤ X ω
          · simp [cutoffSignedPower, hω, abs_of_nonneg (Real.rpow_nonneg hmin_nonneg _)]
          · simp [cutoffSignedPower, hω, abs_of_nonneg (Real.rpow_nonneg hmin_nonneg _)]
    _ ≤ (n : ℝ) ^ (p - 1) := by
      exact Real.rpow_le_rpow hmin_nonneg hmin_le (sub_nonneg.2 hp.le)

omit [MeasurableSpace Ω] in
/-- For Hölder-conjugate `p` and `q`, the absolute `q`-power of the signed cutoff
equals the truncated absolute `p`-power pointwise. -/
lemma cutoffSignedPower_abs_rpow_eq_cutoffPower {p q : ℝ} (hpq : p.HolderConjugate q)
    {X : Ω → ℝ} (n : ℕ) (ω : Ω) :
    |cutoffSignedPower p X n ω| ^ q = cutoffPower p X n ω := by
  have hmin_nonneg : 0 ≤ min |X ω| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
  have habs_sign : |if 0 ≤ X ω then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> norm_num
  -- The conjugacy identity `(p - 1) * q = p` is the normalization step.
  calc
    |cutoffSignedPower p X n ω| ^ q
        = ((min |X ω| (n : ℝ)) ^ (p - 1)) ^ q := by
          by_cases hω : 0 ≤ X ω
          · simp [cutoffSignedPower, hω, abs_of_nonneg (Real.rpow_nonneg hmin_nonneg _)]
          · simp [cutoffSignedPower, hω, abs_of_nonneg (Real.rpow_nonneg hmin_nonneg _)]
    _ = (min |X ω| (n : ℝ)) ^ ((p - 1) * q) := by
      rw [Real.rpow_mul hmin_nonneg]
    _ = (min |X ω| (n : ℝ)) ^ p := by rw [hpq.sub_one_mul_conj]
    _ = cutoffPower p X n ω := rfl

omit [MeasurableSpace Ω] in
/-- For `p > 1`, multiplying a real function by its signed power cutoff dominates
the truncated absolute `p`-power pointwise. -/
lemma cutoffPower_le_mul_cutoffSignedPower {p : ℝ} (hp : 1 < p) {X : Ω → ℝ} (n : ℕ) (ω : Ω) :
    cutoffPower p X n ω ≤ X ω * cutoffSignedPower p X n ω := by
  have hmin_nonneg : 0 ≤ min |X ω| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
  have hpow_nonneg : 0 ≤ (min |X ω| (n : ℝ)) ^ (p - 1) := Real.rpow_nonneg hmin_nonneg _
  have hmin_le_abs : min |X ω| (n : ℝ) ≤ |X ω| := min_le_left _ _
  have hpow_split :
      (min |X ω| (n : ℝ)) ^ p =
        min |X ω| (n : ℝ) * (min |X ω| (n : ℝ)) ^ (p - 1) := by
    by_cases hmin_zero : min |X ω| (n : ℝ) = 0
    · have hp_ne_zero : p ≠ 0 := by linarith
      simp [hmin_zero, Real.zero_rpow hp_ne_zero]
    · have hmin_pos : 0 < min |X ω| (n : ℝ) := by
        exact lt_of_le_of_ne hmin_nonneg (by simpa [eq_comm] using hmin_zero)
      calc
        (min |X ω| (n : ℝ)) ^ p
            = (min |X ω| (n : ℝ)) ^ (1 + (p - 1)) := by ring_nf
        _ = (min |X ω| (n : ℝ)) ^ (1 : ℝ) * (min |X ω| (n : ℝ)) ^ (p - 1) := by
          rw [Real.rpow_add hmin_pos]
        _ = min |X ω| (n : ℝ) * (min |X ω| (n : ℝ)) ^ (p - 1) := by simp
  -- Compare the truncated power with the product after factoring out the common cutoff power.
  calc
    cutoffPower p X n ω
        = min |X ω| (n : ℝ) * (min |X ω| (n : ℝ)) ^ (p - 1) := by
          simpa [cutoffPower] using hpow_split
    _ ≤ |X ω| * (min |X ω| (n : ℝ)) ^ (p - 1) := by
      gcongr
    _ = X ω * cutoffSignedPower p X n ω := by
      by_cases hω : 0 ≤ X ω
      · simp [cutoffSignedPower, hω, abs_of_nonneg hω]
      · have hω' : X ω < 0 := lt_of_not_ge hω
        simp [cutoffSignedPower, hω, abs_of_neg hω']

omit [MeasurableSpace Ω] in
/-- For `p ≥ 0`, the supremum of the truncated absolute `p`-powers over natural
cutoff levels equals the full absolute `p`-power in `ℝ≥0∞`. -/
lemma iSup_cutoffPower_eq {p : ℝ} (hp_nonneg : 0 ≤ p) {X : Ω → ℝ} (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal (cutoffPower p X n ω)) = ENNReal.ofReal (|X ω| ^ p) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    exact ENNReal.ofReal_le_ofReal <|
      Real.rpow_le_rpow (le_min (abs_nonneg _) (Nat.cast_nonneg n)) (min_le_left _ _) hp_nonneg
  · obtain ⟨n, hn⟩ := exists_nat_gt (|X ω|)
    refine le_iSup_of_le n ?_
    have hmin : min |X ω| (n : ℝ) = |X ω| := by
      refine min_eq_left ?_
      exact le_of_lt (by exact_mod_cast hn)
    simp [cutoffPower, hmin]

/-- On a probability space, let `a` and `b` be Hölder conjugates. If every bounded measurable
real test `Y` gives an integrable product `X * Y` and the absolute pairing is bounded by
`C` times the `L^b` norm of `Y`, then `X` belongs to `L^a` and has norm at most `C`. -/
theorem memLp_and_lpNorm_le_of_bounded_measurable_pairing
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} {X : Ω → ℝ} (C : NNReal)
    (hab : a.HolderConjugate b)
    (hpair :
      ∀ ⦃Y : Ω → ℝ⦄, Measurable Y →
        (∃ M : NNReal, ∀ ω, |Y ω| ≤ M) →
        Integrable (X * Y) P ∧
          |∫ ω, X ω * Y ω ∂P| ≤ (C : ℝ) * lpNorm Y (ENNReal.ofReal b) P) :
    MemLp X (ENNReal.ofReal a) P ∧ lpNorm X (ENNReal.ofReal a) P ≤ C := by
  have ha : 1 < a := (Real.holderConjugate_iff.mp hab).1
  have hb : 1 < b := (Real.holderConjugate_iff.mp hab.symm).1
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hb_nonneg : 0 ≤ b := le_of_lt (lt_trans zero_lt_one hb)
  -- Recover integrability of `X` to apply the cutoff estimates to a measurable representative.
  have hX_int : Integrable X P := by
    have hOne_meas : Measurable (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
    have hconst :=
      hpair (Y := fun _ ↦ (1 : ℝ)) hOne_meas ⟨1, fun _ ↦ by norm_num⟩
    simpa using (show Integrable (fun ω ↦ X ω * (1 : ℝ)) P from hconst.1)
  let Xm : Ω → ℝ := hX_int.aestronglyMeasurable.mk X
  have hXm_meas : Measurable Xm := hX_int.aestronglyMeasurable.measurable_mk
  have hXm_eq : X =ᵐ[P] Xm := hX_int.aestronglyMeasurable.ae_eq_mk
  have hpairXm :
      ∀ ⦃Y : Ω → ℝ⦄, Measurable Y →
        (∃ M : NNReal, ∀ ω, |Y ω| ≤ M) →
        Integrable (Xm * Y) P ∧
          |∫ ω, Xm ω * Y ω ∂P| ≤ (C : ℝ) * lpNorm Y (ENNReal.ofReal b) P := by
    intro Y hY_meas hY_bdd
    rcases hpair hY_meas hY_bdd with ⟨hXY_int, hXY_bound⟩
    have hXmY_int : Integrable (Xm * Y) P := by
      refine hXY_int.congr ?_
      filter_upwards [hXm_eq] with ω hω
      simp [hω]
    have hIntegral_eq : ∫ ω, Xm ω * Y ω ∂P = ∫ ω, X ω * Y ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXm_eq] with ω hω
      simp [hω]
    refine ⟨hXmY_int, ?_⟩
    rw [hIntegral_eq]
    exact hXY_bound
  -- Proof comment: the cutoff powers turn the pairing estimate into a uniform bound on the
  -- truncated `a`-moments of the measurable representative `Xm`.
  have hcutoff_int_bound : ∀ n : ℕ,
      Integrable (cutoffPower a Xm n) P ∧
        ∫ ω, cutoffPower a Xm n ω ∂P ≤ (C : ℝ) ^ a := by
    intro n
    rcases cutoffSignedPower_measurable_bound ha hXm_meas n with ⟨hYn_meas, hYn_bdd⟩
    have hYn_memLp : MemLp (cutoffSignedPower a Xm n) (ENNReal.ofReal b) P := by
      rcases hYn_bdd with ⟨M, hM⟩
      refine MemLp.of_bound hYn_meas.aestronglyMeasurable (M : ℝ) ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hM ω
    have hcutoff_int : Integrable (cutoffPower a Xm n) P := by
      have hnorm_int :
          Integrable
            (fun ω ↦ ‖cutoffSignedPower a Xm n ω‖ ^ (ENNReal.ofReal b).toReal) P :=
        (integrable_norm_rpow_iff hYn_meas.aestronglyMeasurable
          (show ENNReal.ofReal b ≠ 0 by positivity) (by simp)).2 hYn_memLp
      refine hnorm_int.congr ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hb_nonneg] using
          cutoffSignedPower_abs_rpow_eq_cutoffPower hab (X := Xm) n ω
    have hcutoff_nonneg : 0 ≤ᵐ[P] cutoffPower a Xm n :=
      Filter.Eventually.of_forall fun ω ↦
        Real.rpow_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n)) _
    rcases hpairXm hYn_meas hYn_bdd with ⟨hpair_int, hpair_bound⟩
    have hpair_lower :
        ∫ ω, cutoffPower a Xm n ω ∂P ≤
          ∫ ω, Xm ω * cutoffSignedPower a Xm n ω ∂P := by
      refine integral_mono hcutoff_int hpair_int ?_
      intro ω
      exact cutoffPower_le_mul_cutoffSignedPower ha (X := Xm) n ω
    have hLp_eq :
        lpNorm (cutoffSignedPower a Xm n) (ENNReal.ofReal b) P =
          (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
      calc
        lpNorm (cutoffSignedPower a Xm n) (ENNReal.ofReal b) P
            = (∫ ω, ‖cutoffSignedPower a Xm n ω‖ ^ b ∂P) ^ (1 / b) := by
                rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
                  hYn_meas.aestronglyMeasurable]
                simp [ENNReal.toReal_ofReal hb_nonneg]
        _ = (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
            congr 1
            refine integral_congr_ae ?_
            exact Filter.Eventually.of_forall fun ω ↦ by
              simpa [Real.norm_eq_abs] using
                cutoffSignedPower_abs_rpow_eq_cutoffPower hab (X := Xm) n ω
    have hmoment_le :
        ∫ ω, cutoffPower a Xm n ω ∂P ≤
          (C : ℝ) * (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
      calc
        ∫ ω, cutoffPower a Xm n ω ∂P
            ≤ ∫ ω, Xm ω * cutoffSignedPower a Xm n ω ∂P := hpair_lower
        _ ≤ |∫ ω, Xm ω * cutoffSignedPower a Xm n ω ∂P| := le_abs_self _
        _ ≤ (C : ℝ) * lpNorm (cutoffSignedPower a Xm n) (ENNReal.ofReal b) P := hpair_bound
        _ = (C : ℝ) * (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by rw [hLp_eq]
    have hcutoff_nonneg_int : 0 ≤ ∫ ω, cutoffPower a Xm n ω ∂P :=
      integral_nonneg_of_ae hcutoff_nonneg
    refine ⟨hcutoff_int, ?_⟩
    by_cases hzero : ∫ ω, cutoffPower a Xm n ω ∂P = 0
    · simpa [hzero] using Real.rpow_nonneg (show 0 ≤ (C : ℝ) from C.2) a
    · have hpos_int : 0 < ∫ ω, cutoffPower a Xm n ω ∂P := by
        exact lt_of_le_of_ne hcutoff_nonneg_int (by simpa [eq_comm] using hzero)
      have hsplit :
          ∫ ω, cutoffPower a Xm n ω ∂P =
            (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a) *
              (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
        have hinv : 1 / a + 1 / b = 1 := by
          simpa [one_div] using hab.inv_add_inv_eq_one
        calc
          ∫ ω, cutoffPower a Xm n ω ∂P
              = (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
          _ = (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a + 1 / b) := by
                  rw [hinv]
          _ = (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a) *
                (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
                  rw [Real.rpow_add hpos_int]
      have hroot_le : (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a) ≤ (C : ℝ) := by
        have hbpow_pos :
            0 < (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) :=
          Real.rpow_pos_of_pos hpos_int _
        have hmul_le :
            (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a) *
                (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) ≤
              (C : ℝ) * (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := by
          calc
            (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / a) *
                (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b)
                = ∫ ω, cutoffPower a Xm n ω ∂P := hsplit.symm
            _ ≤ (C : ℝ) * (∫ ω, cutoffPower a Xm n ω ∂P) ^ (1 / b) := hmoment_le
        exact le_of_mul_le_mul_right hmul_le hbpow_pos
      have hroot_le' : (∫ ω, cutoffPower a Xm n ω ∂P) ^ a⁻¹ ≤ (C : ℝ) := by
        simpa [one_div] using hroot_le
      exact (Real.rpow_inv_le_iff_of_pos hcutoff_nonneg_int (show 0 ≤ (C : ℝ) from C.2)
        ha_pos).1 hroot_le'
  have hcutoff_nonneg : ∀ n : ℕ, 0 ≤ᵐ[P] cutoffPower a Xm n :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n)) _
  -- Proof comment: monotone convergence upgrades the uniform cutoff estimate to the full
  -- `a`-moment bound, and then the `L^a` norm is controlled by `C`.
  have hpower_lintegral :
      ∫⁻ ω, ENNReal.ofReal (|Xm ω| ^ a) ∂P ≤ ENNReal.ofReal ((C : ℝ) ^ a) := by
    have hcutoff_meas : ∀ n : ℕ, Measurable fun ω ↦ ENNReal.ofReal (cutoffPower a Xm n ω) :=
      fun n ↦ by
        simpa [cutoffPower] using ((hXm_meas.abs.min measurable_const).pow_const a).ennreal_ofReal
    have hcutoff_mono :
        Monotone fun n : ℕ ↦ fun ω ↦ ENNReal.ofReal (cutoffPower a Xm n ω) := by
      intro n m hnm ω
      apply ENNReal.ofReal_le_ofReal
      refine Real.rpow_le_rpow (le_min (abs_nonneg _) (Nat.cast_nonneg n)) ?_ ha_nonneg
      exact min_le_min le_rfl (by exact_mod_cast hnm)
    calc
      ∫⁻ ω, ENNReal.ofReal (|Xm ω| ^ a) ∂P
          = ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (cutoffPower a Xm n ω) ∂P := by
              congr with ω
              symm
              exact iSup_cutoffPower_eq ha_nonneg (X := Xm) ω
      _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (cutoffPower a Xm n ω) ∂P := by
            rw [lintegral_iSup hcutoff_meas hcutoff_mono]
      _ ≤ ENNReal.ofReal ((C : ℝ) ^ a) := by
            refine iSup_le fun n ↦ ?_
            have hcutoff_int := (hcutoff_int_bound n).1
            have hcutoff_bound := (hcutoff_int_bound n).2
            rw [← ofReal_integral_eq_lintegral_ofReal hcutoff_int (hcutoff_nonneg n)]
            exact ENNReal.ofReal_le_ofReal hcutoff_bound
  have hpower_integrable : Integrable (fun ω ↦ |Xm ω| ^ a) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hXm_meas.abs.pow_const a).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)).1 ?_
    exact ne_top_of_le_ne_top (by simp) hpower_lintegral
  have hXm_memLp : MemLp Xm (ENNReal.ofReal a) P := by
    rw [← integrable_norm_rpow_iff hXm_meas.aestronglyMeasurable (by positivity) (by simp)]
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal ha_nonneg] using hpower_integrable
  have hXm_lpNorm_le : lpNorm Xm (ENNReal.ofReal a) P ≤ C := by
    have hIntegral_eq :
        ENNReal.ofReal (∫ ω, |Xm ω| ^ a ∂P) =
          ∫⁻ ω, ENNReal.ofReal (|Xm ω| ^ a) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hpower_integrable]
      exact Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hIntegral_toReal :
        (∫⁻ ω, ENNReal.ofReal (|Xm ω| ^ a) ∂P).toReal =
          ∫ ω, |Xm ω| ^ a ∂P := by
      rw [← hIntegral_eq, ENNReal.toReal_ofReal]
      positivity
    have hmoment_toReal_le :
        (∫⁻ ω, ENNReal.ofReal (|Xm ω| ^ a) ∂P).toReal ≤ (C : ℝ) ^ a := by
      exact ENNReal.toReal_le_of_le_ofReal
        (Real.rpow_nonneg (show 0 ≤ (C : ℝ) from C.2) a) hpower_lintegral
    have hmoment_le : ∫ ω, |Xm ω| ^ a ∂P ≤ (C : ℝ) ^ a := by
      simpa [hIntegral_toReal] using hmoment_toReal_le
    have hmoment_nonneg : 0 ≤ ∫ ω, |Xm ω| ^ a ∂P := by
      refine integral_nonneg ?_
      intro ω
      exact Real.rpow_nonneg (abs_nonneg _) _
    have hnorm_eq :
        lpNorm Xm (ENNReal.ofReal a) P = (∫ ω, |Xm ω| ^ a ∂P) ^ (1 / a) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
        hXm_meas.aestronglyMeasurable]
      simp [Real.norm_eq_abs, ENNReal.toReal_ofReal ha_nonneg]
    have hC_eq : ((C : ℝ) ^ a) ^ (1 / a) = C := by
      calc
        ((C : ℝ) ^ a) ^ (1 / a) = (C : ℝ) ^ (a * (1 / a)) := by
          rw [← Real.rpow_mul (show 0 ≤ (C : ℝ) from C.2)]
        _ = (C : ℝ) ^ (1 : ℝ) := by
          congr 1
          field_simp [ha_pos.ne']
        _ = C := by
          rw [Real.rpow_one]
    rw [hnorm_eq]
    calc
      (∫ ω, |Xm ω| ^ a ∂P) ^ (1 / a) ≤ ((C : ℝ) ^ a) ^ (1 / a) := by
        exact Real.rpow_le_rpow hmoment_nonneg hmoment_le (by positivity)
      _ = C := hC_eq
  have hX_memLp : MemLp X (ENNReal.ofReal a) P :=
    (memLp_congr_ae hXm_eq).2 hXm_memLp
  have hlpNorm_eq :
      lpNorm X (ENNReal.ofReal a) P = lpNorm Xm (ENNReal.ofReal a) P := by
    calc
      lpNorm X (ENNReal.ofReal a) P = (eLpNorm X (ENNReal.ofReal a) P).toReal := by
        symm
        exact toReal_eLpNorm
      _ = (eLpNorm Xm (ENNReal.ofReal a) P).toReal := by
        congr 1
        exact eLpNorm_congr_ae hXm_eq
      _ = lpNorm Xm (ENNReal.ofReal a) P := by
        exact toReal_eLpNorm
  exact ⟨hX_memLp, by simpa [hlpNorm_eq] using hXm_lpNorm_le⟩

/-- For Hölder-conjugate exponents `p` and `q`, a real-valued function `X` on a
probability space belongs to `L^p` exactly when its product with every bounded measurable
real test function `Y` is integrable and the absolute pairing integral is bounded by
one nonnegative constant times the `L^q` norm of `Y`. -/
theorem memLp_iff_bounded_measurable_pairing
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℝ} {X : Ω → ℝ}
    (hpq : p.HolderConjugate q) :
    MemLp X (ENNReal.ofReal p) P ↔
      ∃ C : NNReal, ∀ ⦃Y : Ω → ℝ⦄, Measurable Y →
        (∃ M : NNReal, ∀ ω, |Y ω| ≤ M) →
        Integrable (X * Y) P ∧
          |∫ ω, X ω * Y ω ∂P| ≤ (C : ℝ) * lpNorm Y (ENNReal.ofReal q) P := by
  constructor
  · intro hX
    have hp : 1 < p := (Real.holderConjugate_iff.mp hpq).1
    have hq : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
    have hp_nonneg : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp)
    have hq_nonneg : 0 ≤ q := le_of_lt (lt_trans zero_lt_one hq)
    refine ⟨⟨lpNorm X (ENNReal.ofReal p) P, lpNorm_nonneg⟩, ?_⟩
    intro Y hY_meas hY_bdd
    rcases hY_bdd with ⟨M, hM⟩
    -- A bounded measurable test function belongs to `L^q(P)` on a probability space.
    have hY_memLp : MemLp Y (ENNReal.ofReal q) P :=
      MemLp.of_bound hY_meas.aestronglyMeasurable M <|
        Filter.Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using hM ω
    -- Hölder gives integrability of the product.
    have hXY_int : Integrable (X * Y) P :=
      @MemLp.integrable_mul _ _ _ _ _ _ _ _ _ hX hY_memLp hpq.ennrealOfReal
    refine ⟨hXY_int, ?_⟩
    -- Rewrite the Hölder bound in terms of `lpNorm`.
    calc
      |∫ ω, X ω * Y ω ∂P|
          = ‖∫ ω, X ω * Y ω ∂P‖ := by simp
      _ ≤ ∫ ω, ‖X ω * Y ω‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂P := by simp [norm_mul]
      _ ≤ (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂P) ^ (1 / q) :=
        integral_mul_norm_le_Lp_mul_Lq hpq hX hY_memLp
      _ = lpNorm X (ENNReal.ofReal p) P * lpNorm Y (ENNReal.ofReal q) P := by
        symm
        rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hX.aestronglyMeasurable,
          lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
            hY_meas.aestronglyMeasurable]
        simp [ENNReal.toReal_ofReal hp_nonneg, ENNReal.toReal_ofReal hq_nonneg]
      _ = ((⟨lpNorm X (ENNReal.ofReal p) P, lpNorm_nonneg⟩ : NNReal) : ℝ) *
          lpNorm Y (ENNReal.ofReal q) P := by
        rfl
  · rintro ⟨C, hC⟩
    exact (memLp_and_lpNorm_le_of_bounded_measurable_pairing C hpq hC).1

/-- Under a probability measure on Euclidean space, the square of the expected norm of a bounded
continuous complex function is at most its expected squared norm, the square-function case of
Jensen’s inequality. -/
lemma sq_integral_norm_le_integral_norm_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ) :
    (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hnorm_mem : MemLp (fun x ↦ ‖f x‖) 2 μ :=
    MeasureTheory.MemLp.of_bound f.continuous.norm.measurable.aestronglyMeasurable ‖f‖ <|
      Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using f.norm_coe_le_norm x
  have hvariance :
      ProbabilityTheory.variance (fun x ↦ ‖f x‖) μ =
        ∫ x, ‖f x‖ ^ 2 ∂μ - (∫ x, ‖f x‖ ∂μ) ^ 2 := by
    simpa using ProbabilityTheory.variance_eq_sub (μ := μ) hnorm_mem
  have hvariance_nonneg : 0 ≤
      ∫ x, ‖f x‖ ^ 2 ∂μ - (∫ x, ‖f x‖ ∂μ) ^ 2 := by
    rw [← hvariance]
    exact ProbabilityTheory.variance_nonneg (fun x ↦ ‖f x‖) μ
  linarith

/-- For a bounded continuous complex function on Euclidean space with a probability measure,
the squared modulus of its integral is at most the integral of its pointwise squared modulus
by the Cauchy–Schwarz inequality. -/
lemma normSq_integral_le_integral_normSq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ) :
    Complex.normSq (∫ x, f x ∂μ) ≤ ∫ x, Complex.normSq (f x) ∂μ := by
  have hnorm : 0 ≤ ∫ x, ‖f x‖ ∂μ :=
    integral_nonneg (f := fun x => ‖f x‖) (fun x => norm_nonneg (f x))
  calc
    Complex.normSq (∫ x, f x ∂μ) = ‖∫ x, f x ∂μ‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    _ ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) hnorm).2 (norm_integral_le_integral_norm _)
    _ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := sq_integral_norm_le_integral_norm_sq μ f
    _ = ∫ x, Complex.normSq (f x) ∂μ := by
      refine integral_congr_ae <| Filter.Eventually.of_forall fun x => ?_
      simp [Complex.normSq_eq_norm_sq]

end MeasureTheory
