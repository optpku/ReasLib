/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for conditional expectation

Suppose a sequence of almost everywhere strongly measurable real functions
converges almost everywhere and is bounded in absolute value by a common
integrable function. If the measure trimmed to the conditioning
sub-σ-algebra is σ-finite, the conditional expectations converge to the
conditional expectation of the limit both almost everywhere and in `L¹`.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

-- The almost-sure limit inherits the common absolute-value bound.
private theorem ae_abs_limit_le_of_dominated_convergence {XSeq : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (h_bound : ∀ n, ∀ᵐ ω ∂P, |XSeq n ω| ≤ Y ω)
    (h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ XSeq n ω) atTop (𝓝 (X ω))) :
    ∀ᵐ ω ∂P, |X ω| ≤ Y ω := by
  have hY_nonneg : 0 ≤ᵐ[P] Y := (h_bound 0).mono fun ω hω ↦ le_trans (abs_nonneg _) hω
  have hnorm :
      ∀ᵐ ω ∂P, ENNReal.ofReal ‖X ω‖ ≤ ENNReal.ofReal (Y ω) :=
    ae_norm_ofReal_f_le_bound
      (fun n ↦ by simpa [Real.norm_eq_abs] using h_bound n) h_lim
  filter_upwards [hnorm, hY_nonneg] with ω hω hω_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff hω_nonneg).mp <| by
    simpa [Real.norm_eq_abs] using hω

-- An integrably dominated almost-sure limit is integrable.
private theorem integrable_limit_of_dominated_convergence {XSeq : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hXSeq_meas : ∀ n, AEStronglyMeasurable[mΩ] (XSeq n) P)
    (hY : Integrable Y P) (h_bound : ∀ n, ∀ᵐ ω ∂P, |XSeq n ω| ≤ Y ω)
    (h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ XSeq n ω) atTop (𝓝 (X ω))) :
    Integrable X P := by
  -- The limit is a.e.-strongly measurable as an a.e. limit of a.e.-strongly measurable functions.
  have hX_meas : AEStronglyMeasurable[mΩ] X P :=
    aestronglyMeasurable_of_tendsto_ae _ hXSeq_meas h_lim
  -- The inherited domination by `Y` converts measurability into integrability.
  refine Integrable.mono' hY hX_meas ?_
  simpa [Real.norm_eq_abs] using ae_abs_limit_le_of_dominated_convergence (mΩ := mΩ) h_bound h_lim

/-- If a sequence of a.e.-strongly measurable real functions is almost everywhere dominated in
absolute value by an integrable function and converges almost everywhere, its conditional
expectations on a sub-σ-algebra with σ-finite trimmed measure converge almost everywhere to
the conditional expectation of the limit. -/
theorem tendsto_ae_condExp_of_dominated_convergence {ℱ : MeasurableSpace Ω}
    (hℱ : ℱ ≤ mΩ) [SigmaFinite (P.trim hℱ)] {XSeq : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hXSeq_meas : ∀ n, AEStronglyMeasurable[mΩ] (XSeq n) P)
    (hY : Integrable Y P) (h_bound : ∀ n, ∀ᵐ ω ∂P, |XSeq n ω| ≤ Y ω)
    (h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ XSeq n ω) atTop (𝓝 (X ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[XSeq n | ℱ] ω) atTop (𝓝 (P[X | ℱ] ω)) := by
  have hY_nonneg : 0 ≤ᵐ[P] Y := (h_bound 0).mono fun ω hω ↦ le_trans (abs_nonneg _) hω
  -- The pointwise limit is still dominated by `Y`,
  -- hence integrable, before introducing the tail envelope that controls the conditional
  -- expectations.
  have hX_dom : ∀ᵐ ω ∂P, |X ω| ≤ Y ω :=
    ae_abs_limit_le_of_dominated_convergence (mΩ := mΩ) h_bound h_lim
  have hX : Integrable X P :=
    integrable_limit_of_dominated_convergence (mΩ := mΩ) hXSeq_meas hY h_bound h_lim
  -- Build one measurable representative sequence and run the
  -- tail-envelope argument on that common version instead of trying to compare the raw functions
  -- pointwise across different null sets.
  let X0 : Ω → ℝ := hX.1.mk X
  have hX0_meas : Measurable[mΩ] X0 := by
    dsimp [X0]
    exact hX.1.measurable_mk
  have hX_eq_X0 : X =ᵐ[P] X0 := by
    dsimp [X0]
    exact hX.1.ae_eq_mk
  have hX0_dom : ∀ᵐ ω ∂P, |X0 ω| ≤ Y ω := by
    filter_upwards [hX_dom, hX_eq_X0] with ω hω_dom hω_eq
    simpa [hω_eq] using hω_dom
  -- We package the convergence and domination hypotheses into one property for `aeSeq`.
  have hX0_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ XSeq n ω) atTop (𝓝 (X0 ω)) := by
    filter_upwards [h_lim, hX_eq_X0] with ω hω_lim hω_eq
    simpa [hω_eq] using hω_lim
  have h_bound_all : ∀ᵐ ω ∂P, ∀ n, |XSeq n ω| ≤ Y ω := by
    rw [ae_all_iff]
    exact h_bound
  let hf : ∀ n, AEMeasurable[mΩ] (XSeq n) P := fun n ↦ (hXSeq_meas n).aemeasurable
  let p : Ω → (ℕ → ℝ) → Prop := fun ω f ↦
    Tendsto (fun n ↦ f n) atTop (𝓝 (X0 ω)) ∧ ∀ n, |f n| ≤ Y ω
  have hp : ∀ᵐ ω ∂P, p ω (fun n ↦ XSeq n ω) := by
    filter_upwards [hX0_lim, h_bound_all] with ω hω_lim hω_bound
    exact ⟨hω_lim, hω_bound⟩
  -- Supply the ambient measurable space to the anonymous instance binders of `aeSeq`;
  -- the conditioning σ-algebra is also present in this proof.
  let Xrep : ℕ → Ω → ℝ := @aeSeq ℕ Ω ℝ mΩ _ XSeq P hf p
  have hXrep_meas : ∀ n, Measurable[mΩ] (Xrep n) := by
    intro n
    simpa [Xrep] using @aeSeq.measurable ℕ Ω ℝ mΩ _ XSeq P hf p n
  have hXrep_eq : ∀ n, Xrep n =ᵐ[P] XSeq n := by
    intro n
    simpa [Xrep] using @aeSeq.aeSeq_n_eq_fun_n_ae ℕ Ω ℝ mΩ _ XSeq P p _ hf hp n
  have hXrep_prop : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ Xrep n ω) atTop (𝓝 (X0 ω)) ∧ ∀ n, |Xrep n ω| ≤ Y ω := by
    have hmem : ∀ᵐ ω ∂P, ω ∈ (@aeSeqSet ℕ Ω ℝ mΩ _ XSeq P hf p) := by
      exact ae_iff.2 (@aeSeq.measure_compl_aeSeqSet_eq_zero ℕ Ω ℝ mΩ _ XSeq P p _ hf hp)
    filter_upwards [hmem] with ω hω
    simpa [Xrep] using @aeSeq.prop_of_mem_aeSeqSet ℕ Ω ℝ mΩ _ XSeq P p hf ω hω
  -- Each original term is integrable because it is dominated by the same `L¹` function `Y`.
  have hXSeq_int : ∀ n, Integrable (XSeq n) P := by
    intro n
    refine Integrable.mono' hY (hXSeq_meas n) ?_
    simpa [Real.norm_eq_abs] using h_bound n
  have h2Y : Integrable (fun ω ↦ 2 * Y ω) P := by
    simpa using hY.const_mul (2 : ℝ)
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ⨆ k : ℕ, |Xrep (n + k) ω - X0 ω|
  have hZ_meas : ∀ n, Measurable[mΩ] (Z n) := by
    intro n
    have hterm_meas : ∀ k : ℕ, Measurable[mΩ] (fun ω ↦ |Xrep (n + k) ω - X0 ω|) := by
      intro k
      have hsub_meas : Measurable[mΩ] (fun ω ↦ Xrep (n + k) ω - X0 ω) := by
        exact (hXrep_meas (n + k)).sub hX0_meas
      show Measurable[mΩ] (fun ω ↦ |Xrep (n + k) ω - X0 ω|)
      simpa only [Real.norm_eq_abs] using @Measurable.norm ℝ Ω _ _ _ mΩ _ hsub_meas
    show Measurable[mΩ] (fun ω ↦ ⨆ k : ℕ, |Xrep (n + k) ω - X0 ω|)
    exact Measurable.iSup hterm_meas
  -- On the common good set, the tail envelope is nonnegative, bounded by `2Y`, and antitone.
  have hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n := by
    intro n
    filter_upwards [hXrep_prop, hX0_dom] with ω hω_prop hω_X0dom
    have hterm_bound : ∀ k, |Xrep (n + k) ω - X0 ω| ≤ 2 * Y ω := by
      intro k
      calc
        |Xrep (n + k) ω - X0 ω| ≤ |Xrep (n + k) ω| + |X0 ω| := by
          simpa using abs_sub (Xrep (n + k) ω) (X0 ω)
        _ ≤ Y ω + Y ω := add_le_add (hω_prop.2 (n + k)) hω_X0dom
        _ = 2 * Y ω := by ring
    have hbd : BddAbove (Set.range fun k : ℕ ↦ |Xrep (n + k) ω - X0 ω|) :=
      ⟨2 * Y ω, by
        rintro _ ⟨k, rfl⟩
        exact hterm_bound k⟩
    dsimp [Z]
    exact le_ciSup_of_le hbd 0 (by simp)
  have hZ_le : ∀ n, Z n ≤ᵐ[P] fun ω ↦ 2 * Y ω := by
    intro n
    filter_upwards [hXrep_prop, hX0_dom] with ω hω_prop hω_X0dom
    have hterm_bound : ∀ k, |Xrep (n + k) ω - X0 ω| ≤ 2 * Y ω := by
      intro k
      calc
        |Xrep (n + k) ω - X0 ω| ≤ |Xrep (n + k) ω| + |X0 ω| := by
          simpa using abs_sub (Xrep (n + k) ω) (X0 ω)
        _ ≤ Y ω + Y ω := add_le_add (hω_prop.2 (n + k)) hω_X0dom
        _ = 2 * Y ω := by ring
    have hbd : BddAbove (Set.range fun k : ℕ ↦ |Xrep (n + k) ω - X0 ω|) :=
      ⟨2 * Y ω, by
        rintro _ ⟨k, rfl⟩
        exact hterm_bound k⟩
    dsimp [Z]
    exact (ciSup_le_iff hbd).2 hterm_bound
  have hZ_int : ∀ n, Integrable (Z n) P := by
    intro n
    refine Integrable.mono' h2Y (hZ_meas n).aestronglyMeasurable ?_
    filter_upwards [hZ_nonneg n, hZ_le n] with ω hω_nonneg hω_le
    simpa [Real.norm_eq_abs, abs_of_nonneg hω_nonneg] using hω_le
  have hZ_antitone : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → Z m ω ≤ Z n ω := by
    filter_upwards [hXrep_prop, hX0_dom] with ω hω_prop hω_X0dom
    intro n m hnm
    have hterm_bound : ∀ k, |Xrep (n + k) ω - X0 ω| ≤ 2 * Y ω := by
      intro k
      calc
        |Xrep (n + k) ω - X0 ω| ≤ |Xrep (n + k) ω| + |X0 ω| := by
          simpa using abs_sub (Xrep (n + k) ω) (X0 ω)
        _ ≤ Y ω + Y ω := add_le_add (hω_prop.2 (n + k)) hω_X0dom
        _ = 2 * Y ω := by ring
    have hbd : BddAbove (Set.range fun k : ℕ ↦ |Xrep (n + k) ω - X0 ω|) :=
      ⟨2 * Y ω, by
        rintro _ ⟨k, rfl⟩
        exact hterm_bound k⟩
    dsimp [Z]
    refine ciSup_le ?_
    intro k
    refine le_ciSup_of_le hbd (m - n + k) ?_
    have hk : m + k = n + (m - n + k) := by
      omega
    simp [hk]
  -- The tail envelope tends to zero pointwise on the same good set because the original sequence
  -- converges to `X0`.
  have hZ_tendsto_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 0) := by
    filter_upwards [hXrep_prop, hX0_dom] with ω hω_prop hω_X0dom
    let u : ℕ → ℝ := fun n ↦ |Xrep n ω - X0 ω|
    have hu_nonneg : ∀ n, 0 ≤ u n := by
      intro n
      exact abs_nonneg _
    have hu_bound : ∀ n, u n ≤ 2 * Y ω := by
      intro n
      calc
        u n = |Xrep n ω - X0 ω| := rfl
        _ ≤ |Xrep n ω| + |X0 ω| := by
          simpa using abs_sub (Xrep n ω) (X0 ω)
        _ ≤ Y ω + Y ω := add_le_add (hω_prop.2 n) hω_X0dom
        _ = 2 * Y ω := by ring
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ Xrep n ω - X0 ω) atTop (𝓝 0) := by
        simpa using hω_prop.1.sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ X0 ω) atTop (𝓝 (X0 ω)))
      simpa [u] using hsub.abs
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hu_tendsto) (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have htail_lt : ∀ k : ℕ, u (n + k) < ε / 2 := by
      intro k
      have hk := hN (n + k) (le_trans hn (Nat.le_add_right _ _))
      simpa [Real.dist_eq, abs_of_nonneg (hu_nonneg (n + k))] using hk
    have hbd : BddAbove (Set.range fun k : ℕ ↦ u (n + k)) :=
      ⟨ε / 2, by
        rintro _ ⟨k, rfl⟩
        exact le_of_lt (htail_lt k)⟩
    have hsup_le : (⨆ k : ℕ, u (n + k) : ℝ) ≤ ε / 2 := (ciSup_le_iff hbd).2 fun k ↦
      le_of_lt (htail_lt k)
    have hsup_nonneg : 0 ≤ (⨆ k : ℕ, u (n + k) : ℝ) := by
      exact le_ciSup_of_le hbd 0 (by simpa using hu_nonneg n)
    have hsup_lt : (⨆ k : ℕ, u (n + k) : ℝ) < ε := by
      linarith
    simpa [Z, u, Real.dist_eq, abs_of_nonneg hsup_nonneg] using hsup_lt
  -- The conditional expectations of the tail envelopes also converge to `0` almost surely.
  have hcondZ_nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ P[Z n | ℱ] ω := by
    rw [ae_all_iff]
    intro n
    exact condExp_nonneg (hZ_nonneg n)
  have hcondZ_antitone : ∀ᵐ ω ∂P, Antitone (fun n ↦ P[Z n | ℱ] ω) := by
    have hstep : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → P[Z m | ℱ] ω ≤ P[Z n | ℱ] ω := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      intro m
      by_cases hnm : n ≤ m
      · exact (condExp_mono (hZ_int m) (hZ_int n) <|
            hZ_antitone.mono fun ω hω ↦ hω n m hnm).mono fun ω hω _ ↦ hω
      · exact Filter.Eventually.of_forall fun ω hω ↦ False.elim (hnm hω)
    exact hstep.mono fun ω hω n m hnm ↦ hω n m hnm
  have hZ_integral_tendsto : Tendsto (fun n ↦ ∫ ω, Z n ω ∂P) atTop (𝓝 0) := by
    have hZ_norm_bound : ∀ n, ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ 2 * Y ω := by
      intro n
      filter_upwards [hZ_nonneg n, hZ_le n] with ω hω_nonneg hω_le
      simpa [Real.norm_eq_abs, abs_of_nonneg hω_nonneg] using hω_le
    simpa using
      (tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * Y ω)
        (fun n ↦ (hZ_meas n).aestronglyMeasurable) h2Y hZ_norm_bound hZ_tendsto_zero)
  have hcondZ_integral_tendsto :
      Tendsto (fun n ↦ ∫ ω, P[Z n | ℱ] ω ∂P) atTop (𝓝 0) := by
    convert hZ_integral_tendsto using 1
    ext n
    rw [integral_condExp hℱ]
  have hcondZ_tendsto_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Z n | ℱ] ω) atTop (𝓝 0) := by
    have hcondZ_integral_tendsto' :
        Tendsto (fun n ↦ ∫ ω, P[Z n | ℱ] ω ∂P) atTop (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
      simpa using hcondZ_integral_tendsto
    exact tendsto_of_integral_tendsto_of_antitone
      (fun n ↦ integrable_condExp)
      (integrable_zero _ _ P)
      hcondZ_integral_tendsto'
      hcondZ_antitone hcondZ_nonneg
  -- The conditional expectation difference is squeezed by the conditional expectation of `Z n`.
  have hcond_diff_le : ∀ n, |P[XSeq n | ℱ] - P[X | ℱ]| ≤ᵐ[P] P[Z n | ℱ] := by
    intro n
    have hdiff_bound : ∀ᵐ ω ∂P, |XSeq n ω - X ω| ≤ Z n ω := by
      filter_upwards [hXrep_prop, hX0_dom, hXrep_eq n, hX_eq_X0] with ω hω_prop hω_X0dom hω_rep hω_X0
      have hterm_bound : ∀ k, |Xrep (n + k) ω - X0 ω| ≤ 2 * Y ω := by
        intro k
        calc
          |Xrep (n + k) ω - X0 ω| ≤ |Xrep (n + k) ω| + |X0 ω| := by
            simpa using abs_sub (Xrep (n + k) ω) (X0 ω)
          _ ≤ Y ω + Y ω := add_le_add (hω_prop.2 (n + k)) hω_X0dom
          _ = 2 * Y ω := by ring
      have hbd : BddAbove (Set.range fun k : ℕ ↦ |Xrep (n + k) ω - X0 ω|) :=
        ⟨2 * Y ω, by
          rintro _ ⟨k, rfl⟩
          exact hterm_bound k⟩
      calc
        |XSeq n ω - X ω| = |Xrep n ω - X0 ω| := by simp [hω_rep, hω_X0]
        _ ≤ Z n ω := by
          dsimp [Z]
          exact le_ciSup_of_le hbd 0 (by simp)
    have hsub := condExp_sub (hXSeq_int n) hX ℱ
    have habs :
        |P[XSeq n - X | ℱ]| ≤ᵐ[P] P[fun ω ↦ |XSeq n ω - X ω| | ℱ] :=
      MeasureTheory.abs_condExp_ae_le_condExp_abs (m0 := mΩ) (XSeq n - X)
    have hmono : P[fun ω ↦ |XSeq n ω - X ω| | ℱ] ≤ᵐ[P] P[Z n | ℱ] :=
      condExp_mono (((hXSeq_int n).sub hX).abs) (hZ_int n) hdiff_bound
    filter_upwards [hsub, habs, hmono] with ω hω_sub hω_abs hω_mono
    calc
      |P[XSeq n | ℱ] ω - P[X | ℱ] ω| = |P[XSeq n - X | ℱ] ω| := by simp [hω_sub]
      _ ≤ P[fun ω ↦ |XSeq n ω - X ω| | ℱ] ω := hω_abs
      _ ≤ P[Z n | ℱ] ω := hω_mono
  -- Finally, squeeze the conditional-expectation difference by the vanishing tail envelope.
  have hcond_diff_all : ∀ᵐ ω ∂P, ∀ n, |P[XSeq n | ℱ] ω - P[X | ℱ] ω| ≤ P[Z n | ℱ] ω := by
    rw [ae_all_iff]
    exact hcond_diff_le
  filter_upwards [hcond_diff_all, hcondZ_tendsto_zero] with ω hω_diff hω_Z
  have habs_tendsto :
      Tendsto (fun n ↦ |P[XSeq n | ℱ] ω - P[X | ℱ] ω|) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ hω_diff n) hω_Z
  have hsub_tendsto :
      Tendsto (fun n ↦ P[XSeq n | ℱ] ω - P[X | ℱ] ω) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.2 <| by simpa [Real.dist_eq] using habs_tendsto)
  have hadd_tendsto :
      Tendsto (fun n ↦ (P[XSeq n | ℱ] ω - P[X | ℱ] ω) + P[X | ℱ] ω)
        atTop (𝓝 (0 + P[X | ℱ] ω)) :=
    hsub_tendsto.add tendsto_const_nhds
  simpa using hadd_tendsto

/-- If a sequence of a.e.-strongly measurable real functions is almost everywhere dominated in
absolute value by an integrable function and converges almost everywhere, its conditional
expectations on a sub-σ-algebra with σ-finite trimmed measure converge in L¹ to the conditional
expectation of the limit. -/
theorem tendsto_eLpNorm_condExp_of_dominated_convergence {ℱ : MeasurableSpace Ω}
    (hℱ : ℱ ≤ mΩ) [SigmaFinite (P.trim hℱ)] {XSeq : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hXSeq_meas : ∀ n, AEStronglyMeasurable[mΩ] (XSeq n) P)
    (hY : Integrable Y P) (h_bound : ∀ n, ∀ᵐ ω ∂P, |XSeq n ω| ≤ Y ω)
    (h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ XSeq n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n ↦ eLpNorm (P[XSeq n | ℱ] - P[X | ℱ]) 1 P) atTop (𝓝 0) := by
  have hcond :
      Tendsto (fun n ↦ condExpL1 hℱ P (XSeq n)) atTop (𝓝 (condExpL1 hℱ P X)) :=
    tendsto_condExpL1_of_dominated_convergence hℱ Y hXSeq_meas hY
      (fun n ↦ (h_bound n).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω) h_lim
  have hnorm :
      Tendsto
        (fun n ↦ eLpNorm (⇑(condExpL1 hℱ P (XSeq n)) - ⇑(condExpL1 hℱ P X)) 1 P)
        atTop (𝓝 0) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun n ↦ condExpL1 hℱ P (XSeq n)) (condExpL1 hℱ P X)).mp hcond
  have h_eq :
      (fun n ↦ eLpNorm (⇑(condExpL1 hℱ P (XSeq n)) - ⇑(condExpL1 hℱ P X)) 1 P) =
        fun n ↦ eLpNorm (P[XSeq n | ℱ] - P[X | ℱ]) 1 P := by
    funext n
    apply eLpNorm_congr_ae
    exact ((condExp_ae_eq_condExpL1 hℱ (XSeq n)).symm.sub (condExp_ae_eq_condExpL1 hℱ X).symm)
  simpa [h_eq] using hnorm

end MeasureTheory
