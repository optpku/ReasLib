/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Independence.LargeJumps
public import ReasLib.Probability.HasLaw
public import ReasLib.Probability.Process.PartialSum
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ReasLib.Analysis.Sequence.Cesaro
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strong laws for real sample averages

For integrable i.i.d. real variables, the sample averages converge almost surely
to the common expectation. Conversely, almost-sure convergence of the averages
to a finite real limit implies integrability and identifies that limit.
The module also shows that the individual terms divided by their indices
have limit superior zero in the integrable case.

For pairwise independent variables with a common nonnegative law of infinite
first moment, the averages diverge almost surely to positive infinity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 5, 12, and 16.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- An integrable initial coordinate of an i.i.d. real sequence gives a finite sum of the
probabilities of absolute exceedances of `n + 1` at coordinate `n`. -/
private lemma tsum_measure_abs_gt_succ_lt_top_of_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX_iid : IsIID X P)
    (hX0_int : Integrable (X 0) P) :
    (∑' n : ℕ, P {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|}) < ⊤ := by
  have h_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hAbs_int : Integrable (fun ω ↦ |X 0 ω|) P := by
    simpa [Real.norm_eq_abs] using hX0_int.norm
  have hbase_unshift :
      (∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (n : ℝ)}) < ⊤ := by
    simpa using @ProbabilityTheory.tsum_prob_mem_Ioi_lt_top Ω ⟨P⟩ ‹IsProbabilityMeasure P›
      _ hAbs_int (fun ω ↦ abs_nonneg (X 0 ω))
  have hshift_le :
      (∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))}) ≤
        ∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (n : ℝ)} := by
    refine ENNReal.tsum_le_tsum ?_
    intro n
    refine measure_mono ?_
    intro ω hω
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ n
    have hω' : ((n + 1 : ℕ) : ℝ) < |X 0 ω| := by
      simpa [Set.mem_Ioi] using hω
    simpa [Set.mem_Ioi] using lt_of_le_of_lt hn hω'
  have hbase_shift :
      (∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))}) < ⊤ :=
    lt_of_le_of_lt hshift_le hbase_unshift
  calc
    (∑' n : ℕ, P {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|})
        = ∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))} := by
            refine tsum_congr fun n ↦ ?_
            exact ((hX_iid.identDistrib n 0).comp h_abs).measure_mem_eq
              (s := Set.Ioi (((n + 1 : ℕ) : ℝ))) measurableSet_Ioi
    _ < ⊤ := hbase_shift

/-- Almost-sure convergence of the positive-index empirical averages implies that the
absolute value of coordinate `n + 1` exceeds `n + 1` only finitely often almost surely. -/
private lemma measure_limsup_abs_shift_gt_succ_eq_zero_of_ae_tendsto_average
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (h_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop (𝓝 (Y ω))) :
    P (limsup (fun n : ℕ ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |X (n + 1) ω|}) atTop) = 0 := by
  let A : ℕ → Set Ω := fun n ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |X (n + 1) ω|}
  have hAE :
      ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
    filter_upwards [h_tendsto] with ω hω
    have hterm :
        Tendsto (fun n : ℕ ↦ X (n + 1) ω / (n + 1 : ℝ)) atTop (𝓝 0) :=
      Cesaro.tendsto_normalized_term_of_tendsto_average (fun n ↦ X n ω) hω
    have hsmall :
        ∀ᶠ n : ℕ in atTop, |X (n + 1) ω / (n + 1 : ℝ)| < (1 : ℝ) := by
      have hmem :
          ∀ᶠ n : ℕ in atTop, X (n + 1) ω / (n + 1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
        hterm (isOpen_Ioo.mem_nhds <| by constructor <;> norm_num)
      filter_upwards [hmem] with n hn
      simpa [Set.mem_Ioo, abs_lt] using hn
    have hnot_eventually :
        ∀ᶠ n : ℕ in atTop, ω ∉ A n := by
      filter_upwards [hsmall] with n hn hA
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have habs_gt :
          1 < |X (n + 1) ω / (n + 1 : ℝ)| := by
        have hA' : (n + 1 : ℝ) < |X (n + 1) ω| := by
          simpa [A] using hA
        rw [abs_div, abs_of_pos hpos]
        exact (one_lt_div_iff).2 <| Or.inl ⟨hpos, hA'⟩
      exact (not_lt_of_ge (le_of_lt hn)) habs_gt
    have hnot_freq : ¬ ∃ᶠ n : ℕ in atTop, ω ∈ A n := by
      rw [Filter.not_frequently]
      exact hnot_eventually
    simpa [A, Filter.mem_limsup_iff_frequently_mem] using hnot_freq
  -- Proof comment: almost sure exclusion from the limsup is exactly the zero-measure conclusion.
  rw [ae_iff] at hAE
  simpa [A] using hAE

/-- The absolute value of coordinate `n` of an i.i.d. real sequence exceeds `n + 1`
only finitely often almost surely if and only if the initial coordinate is integrable. The two
implications use the second and first Borel–Cantelli lemmas, respectively. -/
private theorem measure_limsup_abs_gt_succ_eq_zero_iff_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX_iid : IsIID X P) :
    P (limsup (fun n : ℕ ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|}) atTop) = 0 ↔ Integrable (X 0) P :=
  by
  classical
  obtain ⟨Y, hY_meas, hY_ae, hY_iid⟩ := hX_iid.exists_measurable_version
  let A : ℕ → Set Ω := fun n ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|}
  let B : ℕ → Set Ω := fun n ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |Y n ω|}
  have hAeqB : ∀ n, A n =ᵐ[P] B n := by
    intro n
    exact (hY_ae n).symm.mono fun ω hω ↦ by
      change ((((n + 1 : ℕ) : ℝ) < |X n ω|) = (((n + 1 : ℕ) : ℝ) < |Y n ω|))
      simp [hω]
  have hlimsup_eq :
      limsup (α := Set Ω) A atTop =ᵐ[P] limsup (α := Set Ω) B atTop := by
    refine eventuallyEqSet_iff.2 ?_
    have hAll : ∀ᵐ ω ∂P, ∀ n, ω ∈ A n ↔ ω ∈ B n := by
      rw [ae_all_iff]
      intro n
      simpa [eventuallyEqSet_iff] using hAeqB n
    filter_upwards [hAll] with ω hω
    have hfreq :
        (∃ᶠ n : ℕ in atTop, ω ∈ A n) ↔ ∃ᶠ n : ℕ in atTop, ω ∈ B n := by
      have hAB : (fun n : ℕ ↦ ω ∈ A n) = fun n : ℕ ↦ ω ∈ B n := by
        funext n
        exact propext (hω n)
      simp [hAB]
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.mem_limsup_iff_frequently_mem]
    exact hfreq
  constructor
  · intro hlimsup_zero
    by_contra hX0_not_int
    have hY0_not_int : ¬ Integrable (Y 0) P := by
      intro hY0_int
      exact hX0_not_int (hY0_int.congr (hY_ae 0))
    have hseries_eq_top :
        (∑' n : ℕ, P (B n)) = ⊤ := by
      simpa [B] using tsum_measure_abs_gt_succ_eq_top_of_not_integrable P Y hY_meas hY_iid hY0_not_int
    have hB_meas : ∀ n, MeasurableSet (B n) := by
      intro n
      change MeasurableSet ((fun ω ↦ |Y n ω|) ⁻¹' Set.Ioi (((n + 1 : ℕ) : ℝ)))
      exact (continuous_abs.measurable.comp (hY_meas n)) measurableSet_Ioi
    have hlimsup_one :
        P (limsup B atTop) = 1 := by
      exact ProbabilityTheory.measure_limsup_eq_one
        (μ := P) (s := B) hB_meas
        (iIndepSet_abs_gt_succ_of_isIID P Y hY_meas hY_iid) hseries_eq_top
    have hA_zero : P (limsup A atTop) = 0 := by
      simpa [A] using hlimsup_zero
    have hmeasure_eq :
        P (limsup (α := Set Ω) A atTop) = P (limsup (α := Set Ω) B atTop) :=
      measure_congr hlimsup_eq
    have hlimsup_zero_B :
        P (limsup B atTop) = 0 := by
      exact hmeasure_eq.symm.trans hA_zero
    have : (0 : ENNReal) = 1 := hlimsup_zero_B.symm.trans hlimsup_one
    exact zero_ne_one this
  · intro hX0_int
    have hY0_int : Integrable (Y 0) P := by
      exact hX0_int.congr (hY_ae 0).symm
    have hseries_lt_top :
        (∑' n : ℕ, P (B n)) < ⊤ := by
      simpa [B] using tsum_measure_abs_gt_succ_lt_top_of_integrable P Y hY_iid hY0_int
    have hlimsup_zero_B :
        P (limsup B atTop) = 0 := by
      exact MeasureTheory.measure_limsup_atTop_eq_zero (ne_of_lt hseries_lt_top)
    have hmeasure_eq :
        P (limsup (α := Set Ω) A atTop) = P (limsup (α := Set Ω) B atTop) :=
      measure_congr hlimsup_eq
    have hA_zero : P (limsup A atTop) = 0 := by
      exact hmeasure_eq.trans hlimsup_zero_B
    simpa [A] using hA_zero

/-- If the empirical averages of an independent identically distributed real sequence
`X₁, X₂, …` converge almost surely to `Y`, then `X₁` is integrable and `Y` is almost
surely equal to the common expectation of `X₁`. The large-jump criterion gives integrability
and the strong law identifies the limit. -/
theorem integrable_and_ae_eq_expectation_of_ae_tendsto_iid_average
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (h_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop (𝓝 (Y ω))) :
    Integrable (X 1) P ∧ Y =ᵐ[P] fun _ ↦ P[X 1] := by
  have hX1_int :
      Integrable (X 1) P := by
    -- Proof comment: the private large-jump criterion applies directly to the shifted i.i.d.
    -- sequence from the statement.
    refine
      (measure_limsup_abs_gt_succ_eq_zero_iff_integrable
        P (fun n ↦ X (n + 1)) hX_iid).mp ?_
    exact measure_limsup_abs_shift_gt_succ_eq_zero_of_ae_tendsto_average P X Y h_tendsto
  have hX_pairwise : Pairwise fun i j ↦ X (i + 1) ⟂ᵢ[P] X (j + 1) := by
    intro i j hij
    exact hX_iid.iIndepFun.indepFun hij
  have hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P := by
    intro n
    simpa using hX_iid.identDistrib n 0
  have hSLLN :
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop (𝓝 P[X 1]) := by
    -- Proof comment: once integrability is known, the strong law supplies the canonical limit.
    simpa using
      ProbabilityTheory.strong_law_ae_real (fun n ↦ X (n + 1)) hX1_int hX_pairwise hX_ident
  -- Proof comment: almost-sure limits in `ℝ` are unique, so the given limit agrees with the
  -- strong-law limit.
  exact ⟨hX1_int, MeasureTheory.AEEqFun.tendsto_ae_unique h_tendsto hSLLN⟩

/-- If the positive-index coordinates of a real sequence are i.i.d. and `X 1` is integrable,
the strong law implies that the extended-real limsup of `Xₙ / n` is almost surely zero. -/
theorem ae_limsup_div_succ_eq_zero_of_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_integrable : Integrable (X 1) P) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (((X (n + 1) ω) / (n + 1 : ℝ)) : EReal)) atTop = 0 := by
  have hX_pairwise : Pairwise fun i j ↦ X (i + 1) ⟂ᵢ[P] X (j + 1) := by
    -- Proof comment: pairwise independence is the pairwise shadow of the `IsIID` hypothesis.
    intro i j hij
    exact hX_iid.iIndepFun.indepFun hij
  have hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P := by
    -- Proof comment: every shifted coordinate has the same law as `X 1`.
    intro n
    simpa using hX_iid.identDistrib n 0
  have havg :
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop (𝓝 P[X 1]) := by
    -- Proof comment: the strong law gives the almost-sure limit of the shifted empirical means.
    simpa using
      ProbabilityTheory.strong_law_ae_real (fun n ↦ X (n + 1)) hX1_integrable hX_pairwise hX_ident
  have hreal :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X (n + 1) ω / (n + 1 : ℝ)) atTop (𝓝 0) := by
    -- Proof comment: pointwise on the strong-law event, convert average convergence to term
    -- convergence by the deterministic identity above.
    filter_upwards [havg] with ω hω
    exact Cesaro.tendsto_normalized_term_of_tendsto_average (u := fun n ↦ X n ω) hω
  have hereal :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((X (n + 1) ω) / (n + 1 : ℝ)) : EReal)) atTop (𝓝 0) := by
    -- Proof comment: coercion from `ℝ` to `EReal` preserves the limit.
    filter_upwards [hreal] with ω hω
    simpa only [EReal.coe_zero, EReal.coe_div] using EReal.tendsto_coe.2 hω
  filter_upwards [hereal] with ω hω
  simpa using hω.limsup_eq

/-- For a real sequence whose positive-index coordinates are i.i.d. under `P`, integrability
of `Z 1` implies that the one-based Cesàro averages converge almost surely to `P[Z 1]`. -/
theorem strong_law_ae_real_of_isIID
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hZ_int : Integrable (Z 1) P) (hZ_iid : IsIID (fun n ↦ Z (n + 1)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Z (i + 1) ω) / n) atTop (𝓝 P[Z 1]) := by
  have hZ_pairwise : Pairwise fun i j ↦ Z (i + 1) ⟂ᵢ[P] Z (j + 1) := by
    intro i j hij
    exact hZ_iid.iIndepFun.indepFun hij
  have hZ_ident : ∀ n, IdentDistrib (Z (n + 1)) (Z 1) P P := by
    intro n
    simpa using hZ_iid.identDistrib n 0
  simpa using strong_law_ae_real (fun n ↦ Z (n + 1)) hZ_int hZ_pairwise hZ_ident

/-- After applying `ENNReal.ofReal`, truncating `id` at level `n`
simply keeps the nonnegative window `(0, n]`. -/
private lemma ofReal_truncation_id_eq_indicator (n : ℕ) :
    (fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.truncation id n x)) =
      Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ)) (fun x : ℝ ↦ ENNReal.ofReal x) := by
  funext x
  by_cases hx_pos : 0 < x
  · by_cases hx_le : x ≤ n
    · have hmem : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
        constructor
        · linarith
        · exact_mod_cast hx_le
      have hmem' : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx_pos, by exact_mod_cast hx_le⟩
      simp [ProbabilityTheory.truncation, hmem, hmem']
    · have hnotmem : x ∉ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
        simp [hx_le]
      have hnotmem' : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := by
        simp [hx_le]
      simp [ProbabilityTheory.truncation, hnotmem, hnotmem']
  · have hx_nonpos : x ≤ 0 := le_of_not_gt hx_pos
    have hnotmem' : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := by
      simp [hx_pos]
    by_cases hmem : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
    · simp [ProbabilityTheory.truncation, hmem, hnotmem', hx_nonpos]
    · simp [ProbabilityTheory.truncation, hmem, hnotmem']

/-- The `ENNReal.ofReal` truncation sequence is monotone in the cutoff
level. -/
private lemma monotone_ofReal_truncation_id :
    Monotone (fun n : ℕ ↦ fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.truncation id n x)) := by
  intro n k hnk x
  change
    ENNReal.ofReal (ProbabilityTheory.truncation id n x) ≤
      ENNReal.ofReal (ProbabilityTheory.truncation id k x)
  have hleft := congrArg (fun f : ℝ → ENNReal ↦ f x) (ofReal_truncation_id_eq_indicator n)
  have hright := congrArg (fun f : ℝ → ENNReal ↦ f x) (ofReal_truncation_id_eq_indicator k)
  have hleft' :
      ENNReal.ofReal (ProbabilityTheory.truncation id n x) =
        Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ)) (fun x : ℝ ↦ ENNReal.ofReal x) x := by
    simpa using hleft
  have hright' :
      ENNReal.ofReal (ProbabilityTheory.truncation id k x) =
        Set.indicator (Set.Ioc (0 : ℝ) (k : ℝ)) (fun x : ℝ ↦ ENNReal.ofReal x) x := by
    simpa using hright
  rw [hleft', hright']
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)
  · have hx' : x ∈ Set.Ioc (0 : ℝ) (k : ℝ) := by
      refine ⟨hx.1, ?_⟩
      exact le_trans hx.2 (by exact_mod_cast hnk)
    simp [hx, hx']
  · by_cases hx' : x ∈ Set.Ioc (0 : ℝ) (k : ℝ)
    · simp [hx, hx']
    · simp [hx, hx']

/-- For `x ≥ 0`, the nonnegative truncations
`ENNReal.ofReal (ProbabilityTheory.truncation id n x)` increase to `ENNReal.ofReal x`. -/
private lemma iSup_ofReal_truncation_id_nat_eq {x : ℝ} (hx : 0 ≤ x) :
    (⨆ n : ℕ, ENNReal.ofReal (ProbabilityTheory.truncation id n x)) = ENNReal.ofReal x := by
  refine le_antisymm ?_ ?_
  · -- Proof comment: every truncation is bounded above by the original nonnegative value.
    refine iSup_le fun n ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      ProbabilityTheory.truncation id n x ≤ |ProbabilityTheory.truncation id n x| := le_abs_self _
      _ ≤ |x| := ProbabilityTheory.abs_truncation_le_abs_self _ _ _
      _ = x := abs_of_nonneg hx
  · -- Proof comment: once the cutoff exceeds `x`, the truncation agrees exactly with `x`.
    refine le_iSup_of_le (Nat.ceil x + 1) ?_
    have hx_lt : |x| < ((Nat.ceil x + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg hx]
      exact lt_of_le_of_lt (Nat.le_ceil x) (by exact_mod_cast Nat.lt_succ_self (Nat.ceil x))
    rw [ProbabilityTheory.truncation_eq_self hx_lt]
    simp

/-- If a nonnegative law has uniformly bounded truncation
expectations, then its first moment is finite. -/
private lemma integrable_id_of_nonneg_of_boundedTruncationIntegrals
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x) (m : ℝ)
    (hbound : ∀ n : ℕ, ∫ x, ProbabilityTheory.truncation id n x ∂μ ≤ m) :
    Integrable id μ := by
  have hm_nonneg : 0 ≤ m := by
    have hzero := hbound 0
    simpa [ProbabilityTheory.truncation_zero] using hzero
  let f : ℕ → ℝ → ENNReal := fun n x ↦ ENNReal.ofReal (ProbabilityTheory.truncation id n x)
  have hf_meas (n : ℕ) : AEMeasurable (f n) μ := by
    exact (aestronglyMeasurable_id.truncation.aemeasurable.ennreal_ofReal)
  have hf_mono : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x) := by
    filter_upwards [hnonneg] with x hx
    intro n k hnk
    exact monotone_ofReal_truncation_id hnk x
  have hlin_bound (n : ℕ) : ∫⁻ x, f n x ∂μ ≤ ENNReal.ofReal m := by
    have htrunc_nonneg : 0 ≤ᵐ[μ] fun x ↦ ProbabilityTheory.truncation id n x := by
      filter_upwards [hnonneg] with x hx
      exact ProbabilityTheory.truncation_nonneg (n : ℝ) hx
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (aestronglyMeasurable_id.integrable_truncation) htrunc_nonneg]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlin_top :
      ∫⁻ x, ENNReal.ofReal x ∂μ ≤ ENNReal.ofReal m := by
    have hiSup_eq :
        (fun x ↦ ENNReal.ofReal x) =ᵐ[μ] fun x ↦ ⨆ n : ℕ, f n x := by
      filter_upwards [hnonneg] with x hx
      simpa [f] using (iSup_ofReal_truncation_id_nat_eq hx).symm
    calc
      ∫⁻ x, ENNReal.ofReal x ∂μ = ∫⁻ x, ⨆ n : ℕ, f n x ∂μ := by
        exact lintegral_congr_ae hiSup_eq
      _ = ⨆ n : ℕ, ∫⁻ x, f n x ∂μ := by
        rw [MeasureTheory.lintegral_iSup' hf_meas hf_mono]
      _ ≤ ENNReal.ofReal m := by
        exact iSup_le hlin_bound
  have hne_top : ∫⁻ x, ENNReal.ofReal (id x) ∂μ ≠ (⊤ : ENNReal) := by
    exact ne_of_lt (lt_of_le_of_lt hlin_top ENNReal.ofReal_lt_top)
  exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    aestronglyMeasurable_id hnonneg).1 hne_top

/-- For pairwise independent real random variables with a common almost surely nonnegative
probability law of infinite first moment, the positive-index empirical averages tend to
`atTop` almost surely. -/
theorem ae_tendsto_average_atTop_of_nonneg_of_not_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : ProbabilityMeasure ℝ)
    (X : ℕ → Ω → ℝ) (h_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (h_law : ∀ n : ℕ, HasLaw (X n) (μ : Measure ℝ) P)
    (hμ_nonneg : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (hμ_notInt : ¬ Integrable id (μ : Measure ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ+ ↦ partialSum X (n : ℕ) ω / (n : ℝ)) atTop atTop := by
  have hX_nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω := by
    rw [ae_all_iff]
    intro n
    exact ((h_law n).ae_iff (p := fun x : ℝ ↦ 0 ≤ x) (by fun_prop)).2 hμ_nonneg
  have htrunc_slln :
      ∀ m : ℕ, ∀ᵐ ω ∂P,
        Tendsto
          (fun n : ℕ+ ↦
            (∑ i ∈ Finset.range (n : ℕ), ProbabilityTheory.truncation (X i) m ω) / (n : ℝ))
          atTop
          (𝓝 (∫ x, ProbabilityTheory.truncation id m x ∂(μ : Measure ℝ))) := by
    intro m
    have htrunc_int :
        Integrable (ProbabilityTheory.truncation (X 0) m) P :=
      (h_law 0).aemeasurable.aestronglyMeasurable.integrable_truncation
    have htrunc_pairwise :
        Pairwise
          (fun i j ↦
            ProbabilityTheory.truncation (X i) m ⟂ᵢ[P] ProbabilityTheory.truncation (X j) m) := by
      intro i j hij
      exact
        (h_indep hij).comp
          (measurable_id.indicator measurableSet_Ioc)
          (measurable_id.indicator measurableSet_Ioc)
    have htrunc_ident :
        ∀ i, IdentDistrib (ProbabilityTheory.truncation (X i) m)
          (ProbabilityTheory.truncation (X 0) m) P P := by
      intro i
      exact (HasLaw.identDistrib (h_law i) (h_law 0)).truncation
    have htrunc_integral_eq :
        ∫ ω, ProbabilityTheory.truncation (X 0) m ω ∂P =
          ∫ x, ProbabilityTheory.truncation id m x ∂(μ : Measure ℝ) := by
      simpa [ProbabilityTheory.truncation, Function.comp_def] using
        (h_law 0).integral_comp
          (f := ProbabilityTheory.truncation id m)
          (aestronglyMeasurable_id.truncation)
    have hnat :
        ∀ᵐ ω ∂P,
          Tendsto
            (fun n : ℕ ↦
              (∑ i ∈ Finset.range n, ProbabilityTheory.truncation (X i) m ω) / n)
            atTop
            (𝓝 (∫ x, ProbabilityTheory.truncation id m x ∂(μ : Measure ℝ))) := by
      -- Proof comment: bounded truncations are integrable, so the strong law applies to them.
      simpa [htrunc_integral_eq] using
        ProbabilityTheory.strong_law_ae_real
          (fun i ↦ ProbabilityTheory.truncation (X i) m) htrunc_int htrunc_pairwise htrunc_ident
    filter_upwards [hnat] with ω hω
    exact (PNat.tendsto_comp_val_iff).2 hω
  have hall_trunc :
      ∀ᵐ ω ∂P, ∀ m : ℕ,
        Tendsto
          (fun n : ℕ+ ↦
            (∑ i ∈ Finset.range (n : ℕ), ProbabilityTheory.truncation (X i) m ω) / (n : ℝ))
          atTop
          (𝓝 (∫ x, ProbabilityTheory.truncation id m x ∂(μ : Measure ℝ))) := by
    rw [ae_all_iff]
    intro m
    exact htrunc_slln m
  filter_upwards [hall_trunc, hX_nonneg] with ω hωtrunc hωnonneg
  refine tendsto_atTop.2 fun b ↦ ?_
  have h_unbounded : ∃ m : ℕ, b < ∫ y, truncation id m y ∂(μ : Measure ℝ) := by
    by_contra! hbound
    exact hμ_notInt (integrable_id_of_nonneg_of_boundedTruncationIntegrals hμ_nonneg b hbound)
  obtain ⟨m, hm⟩ := h_unbounded
  have hpointwise :
      ∀ n : ℕ+,
        (∑ i ∈ Finset.range (n : ℕ), ProbabilityTheory.truncation (X i) m ω) / (n : ℝ) ≤
          partialSum X (n : ℕ) ω / (n : ℝ) := by
    intro n
    have hsum_le :
        ∑ i ∈ Finset.range (n : ℕ), ProbabilityTheory.truncation (X i) m ω ≤
          partialSum X (n : ℕ) ω := by
      unfold partialSum
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hXi_nonneg : 0 ≤ X i ω := hωnonneg i
      calc
        ProbabilityTheory.truncation (X i) m ω ≤
            |ProbabilityTheory.truncation (X i) m ω| := le_abs_self _
        _ ≤ |X i ω| := ProbabilityTheory.abs_truncation_le_abs_self _ _ _
        _ = X i ω := abs_of_nonneg hXi_nonneg
    exact div_le_div_of_nonneg_right hsum_le (by positivity : 0 ≤ (n : ℝ))
  filter_upwards [(hωtrunc m).eventually (eventually_gt_nhds hm)] with n hn
  exact hn.le.trans (hpointwise n)

end ProbabilityTheory
