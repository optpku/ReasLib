/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.Centering
public import ReasLib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
public import ReasLib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Doob decomposition in discrete time

An adapted integrable real process decomposes into a martingale and a predictable process
starting at zero. The components are unique up to almost-sure equality at each time, and
taking the predictable part commutes with stopping in the same sense.

The predictable part is almost surely increasing exactly when the process is a
submartingale under a finite measure. For a supermartingale the predictable part is
decreasing. If the supermartingale is uniformly integrable, its predictable part has
an integrable dominating variable and its martingale part is uniformly integrable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 10.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

namespace MeasureTheory

/-- An adapted, integrable real-valued process in discrete time is the sum of its canonical
martingale part and its predictable part, which vanishes at time zero, when the filtration
is sigma-finite for the measure. -/
public theorem canonical_doobDecomposition [SigmaFiniteFiltration μ ℱ] {X : ℕ → Ω → ℝ}
    (hX_adapted : Adapted ℱ X) (hX_int : ∀ n, Integrable (X n) μ) :
    IsStronglyPredictable ℱ (predictablePart X ℱ μ) ∧
      predictablePart X ℱ μ 0 = 0 ∧
      Martingale (martingalePart X ℱ μ) ℱ μ ∧
      martingalePart X ℱ μ + predictablePart X ℱ μ = X :=
  ⟨isPredictable_predictablePart, predictablePart_zero,
    martingale_martingalePart hX_adapted.stronglyAdapted hX_int,
    martingalePart_add_predictablePart ℱ μ X⟩

/-- For a timewise integrable real process, taking the predictable part commutes
almost surely at each time with stopping at a stopping time for the sigma-finite filtration. -/
public lemma predictablePart_stoppedProcess_ae_eq [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, Integrable (Y n) μ) (τ : Ω → ℕ∞)
    (hτ : IsStoppingTime ℱ τ) :
    ∀ n, predictablePart (stoppedProcess Y τ) ℱ μ n =ᵐ[μ]
      stoppedProcess (predictablePart Y ℱ μ) τ n := by
  intro n
  induction n with
  | zero =>
      -- both predictable parts start at `0`, so the stopped process also starts
      -- at `0`.
      filter_upwards with ω
      change predictablePart (stoppedProcess Y τ) ℱ μ 0 ω =
        predictablePart Y ℱ μ (min ((0 : ℕ) : ℕ∞) (τ ω)).untopA ω
      have hzero : min ((0 : ℕ) : ℕ∞) (τ ω) = ((0 : ℕ) : ℕ∞) := min_eq_left bot_le
      rw [hzero]
      change predictablePart (stoppedProcess Y τ) ℱ μ 0 ω = predictablePart Y ℱ μ 0 ω
      simp only [predictablePart_zero]
  | succ n ih =>
      -- compare the one-step predictable increments after rewriting the stopped
      -- increment as an indicator of the original increment.
      have hcond :
          μ[stoppedProcess Y τ (n + 1) - stoppedProcess Y τ n | ℱ n] =ᵐ[μ]
            Set.indicator {ω | τ ω ≤ n}ᶜ (μ[Y (n + 1) - Y n | ℱ n]) := by
        rw [stoppedProcess_succ_sub_eq_indicator]
        exact condExp_indicator ((hY (n + 1)).sub (hY n)) ((hτ.measurableSet_le n).compl)
      calc
        predictablePart (stoppedProcess Y τ) ℱ μ (n + 1)
            = predictablePart (stoppedProcess Y τ) ℱ μ n +
                μ[stoppedProcess Y τ (n + 1) - stoppedProcess Y τ n | ℱ n] := by
                  rw [predictablePart_add_one]
        _ =ᵐ[μ] stoppedProcess (predictablePart Y ℱ μ) τ n +
              Set.indicator {ω | τ ω ≤ n}ᶜ (μ[Y (n + 1) - Y n | ℱ n]) := by
              simpa using ih.add hcond
        _ = stoppedProcess (predictablePart Y ℱ μ) τ n +
              Set.indicator {ω | τ ω ≤ n}ᶜ
                (predictablePart Y ℱ μ (n + 1) - predictablePart Y ℱ μ n) := by
              congr 2
              ext ω
              simp [predictablePart_add_one]
        _ = stoppedProcess (predictablePart Y ℱ μ) τ (n + 1) := by
              ext ω
              have hω := congrFun
                (stoppedProcess_succ_sub_eq_indicator τ (predictablePart Y ℱ μ) n) ω
              have hω' := sub_eq_iff_eq_add.mp hω
              simpa [add_comm] using hω'.symm

variable {X M A : ℕ → Ω → ℝ}

private theorem integrable_predictable_component (hM : Martingale M ℱ μ) (hMX : M + A = X)
    (hX_int : ∀ n, Integrable (X n) μ) :
    ∀ n, Integrable (A n) μ := by
  intro n
  have hA_eq : A n = X n - M n := by
    ext ω
    have hω := congrFun (congrFun hMX n) ω
    exact eq_sub_iff_add_eq.mpr (by simpa only [Pi.add_apply, add_comm] using hω)
  simpa [hA_eq] using (hX_int n).sub (hM.integrable n)

/-- For a sigma-finite filtration, if an integrable real-valued process is the sum of a
martingale and a predictable process vanishing at time zero, the predictable component agrees
almost everywhere at each time with the canonical predictable part. -/
public theorem doobDecomposition_predictablePart_ae_eq [SigmaFiniteFiltration μ ℱ]
    (hM : Martingale M ℱ μ) (hA_pred : IsStronglyPredictable ℱ A) (hA_zero : A 0 = 0)
    (hMX : M + A = X) (hX_int : ∀ n, Integrable (X n) μ) :
    ∀ n, A n =ᵐ[μ] predictablePart X ℱ μ n := by
  have hA : StronglyAdapted ℱ fun n ↦ A (n + 1) := hA_pred.measurable_add_one
  have hA_int : ∀ n, Integrable (A n) μ :=
    integrable_predictable_component hM hMX hX_int
  intro n
  simpa [hMX] using (predictablePart_add_ae_eq hM hA hA_zero hA_int n).symm

/-- For a sigma-finite filtration, if an integrable real-valued process is the sum of a
martingale and a predictable process vanishing at time zero, the martingale component agrees
almost everywhere at each time with the canonical martingale part. -/
public theorem doobDecomposition_martingalePart_ae_eq [SigmaFiniteFiltration μ ℱ]
    (hM : Martingale M ℱ μ) (hA_pred : IsStronglyPredictable ℱ A) (hA_zero : A 0 = 0)
    (hMX : M + A = X) (hX_int : ∀ n, Integrable (X n) μ) :
    ∀ n, M n =ᵐ[μ] martingalePart X ℱ μ n := by
  have hA : StronglyAdapted ℱ fun n ↦ A (n + 1) := hA_pred.measurable_add_one
  have hA_int : ∀ n, Integrable (A n) μ :=
    integrable_predictable_component hM hMX hX_int
  intro n
  simpa [hMX] using (martingalePart_add_ae_eq hM hA hA_zero hA_int n).symm

/-- Under a finite measure, an adapted, integrable real-valued process in discrete time is a
submartingale if and only if its canonical predictable part is almost surely monotone in time. -/
public theorem submartingale_iff_ae_monotone_predictablePart [IsFiniteMeasure μ]
    (hX_adapted : Adapted ℱ X) (hX_int : ∀ n, Integrable (X n) μ) :
    Submartingale X ℱ μ ↔ ∀ᵐ ω ∂μ, Monotone (fun n ↦ predictablePart X ℱ μ n ω) := by
  constructor
  · exact Submartingale.monotone_predictablePart
  · intro hmono
    refine submartingale_of_condExp_sub_nonneg_nat hX_adapted.stronglyAdapted hX_int fun n ↦ ?_
    filter_upwards [hmono] with ω hω
    have hstep : predictablePart X ℱ μ n ω ≤ predictablePart X ℱ μ (n + 1) ω :=
      hω (Nat.le_succ n)
    rw [predictablePart_add_one, Pi.add_apply] at hstep
    exact nonneg_of_le_add_right hstep

variable [SigmaFiniteFiltration μ ℱ]

/-- The predictable part in Doob's decomposition of a supermartingale
is almost surely antitone in deterministic time. -/
public theorem supermartingale_ae_antitone_predictablePart
    (hX : Supermartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, Antitone (fun n ↦ predictablePart X ℱ μ n ω) := by
  have hstep :
      ∀ n, predictablePart X ℱ μ (n + 1) ≤ᵐ[μ] predictablePart X ℱ μ n := by
    intro n
    -- Each one-step increment of the predictable part is the conditional expectation of a
    -- supermartingale increment, hence it is almost surely nonpositive.
    have hstep_condExp : μ[X (n + 1) | ℱ n] ≤ᵐ[μ] X n :=
      hX.condExp_ae_le (Nat.le_succ n)
    have hstep_diff : μ[X (n + 1) - X n | ℱ n] ≤ᵐ[μ] 0 := by
      refine (condExp_sub (hX.integrable (n + 1)) (hX.integrable n) (ℱ n)).trans_le ?_
      filter_upwards [hstep_condExp] with ω hω
      simpa [condExp_of_stronglyMeasurable (ℱ.le n) (hX.stronglyAdapted n) (hX.integrable n)]
        using sub_nonpos.2 hω
    -- Rewriting the predictable part as a range-sum isolates exactly that last increment.
    filter_upwards [hstep_diff] with ω hω
    simpa [predictablePart, Finset.sum_apply, Finset.sum_range_succ] using
      add_le_add_left hω (∑ i ∈ Finset.range n, μ[X (i + 1) - X i | ℱ i] ω)
  -- Succ-step monotonicity upgrades to an antitone deterministic-time path.
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  exact antitone_nat_of_succ_le hω

/-- Under a finite measure, the integral of a real submartingale's canonical predictable part
at time `n` is bounded by the sum of its initial and terminal absolute integrals. -/
public theorem Submartingale.integral_predictablePart_le [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) (n : ℕ) :
    μ[fun ω ↦ predictablePart X ℱ μ n ω] ≤
      μ[fun ω ↦ |X 0 ω|] + μ[fun ω ↦ |X n ω|] := by
  let M : ℕ → Ω → ℝ := martingalePart X ℱ μ
  have hM : Martingale M ℱ μ := martingale_martingalePart hX.stronglyAdapted hX.integrable
  have hM0 : M 0 = X 0 := by
    -- Proof comment: at time `0`, the predictable part vanishes, so the martingale part is `X₀`.
    exact martingalePart_zero
  have hA_eq : (fun ω ↦ predictablePart X ℱ μ n ω) = X n - M n := by
    -- Proof comment: solve the Doob decomposition identity for the predictable part at time `n`.
    funext ω
    have hω := congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
    exact eq_sub_iff_add_eq.mpr (by simpa [M, Pi.add_apply, add_comm] using hω)
  have hM_integral_eq : μ[M n] = μ[X 0] := by
    -- Proof comment: deterministic-time expectations of a martingale are constant.
    calc
      μ[M n] = μ[M 0] := by
        symm
        simpa [MeasureTheory.setIntegral_univ] using
          hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      _ = μ[X 0] := by rw [hM0]
  have hsum_bound :
      |μ[X n]| + |μ[X 0]| ≤ μ[fun ω ↦ |X 0 ω|] + μ[fun ω ↦ |X n ω|] := by
    have hXn_bound : |μ[X n]| ≤ μ[fun ω ↦ |X n ω|] := abs_integral_le_integral_abs (f := X n)
    have hX0_bound : |μ[X 0]| ≤ μ[fun ω ↦ |X 0 ω|] := abs_integral_le_integral_abs (f := X 0)
    linarith
  have hsplit_integral :
      μ[fun ω ↦ predictablePart X ℱ μ n ω] = μ[X n] - μ[M n] := by
    rw [hA_eq]
    change (∫ ω, X n ω - M n ω ∂μ) = _
    exact integral_sub (hX.integrable n) (hM.integrable n)
  have htriangle :
      μ[X n] - μ[M n] ≤ |μ[X n]| + |μ[X 0]| := by
    have hleft : μ[X n] ≤ |μ[X n]| := le_abs_self _
    have hright : -μ[M n] ≤ |μ[X 0]| := by
      rw [hM_integral_eq]
      exact neg_le_abs (μ[X 0])
    linarith
  have hfirst :
      μ[fun ω ↦ predictablePart X ℱ μ n ω] ≤ |μ[X n]| + |μ[X 0]| := by
    rw [hsplit_integral]
    exact htriangle
  exact hfirst.trans hsum_bound

open scoped ENNReal

/-- The predictable part of a supermartingale is almost surely
nonpositive at every deterministic time. -/
private theorem predictablePart_nonpos_ae
    (hX : Supermartingale X ℱ μ) :
    ∀ n, predictablePart X ℱ μ n ≤ᵐ[μ] 0 := by
  intro n
  -- Compare the predictable part at time `n` with its initial value `0`.
  filter_upwards [supermartingale_ae_antitone_predictablePart hX] with
    ω hω
  simpa [predictablePart_zero] using hω (Nat.zero_le n)

/-- The predictable part of a uniformly integrable supermartingale is
almost surely dominated in absolute value by one integrable random variable. -/
public theorem Supermartingale.exists_integrable_bound_predictablePart
    (hX : Supermartingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ n, |predictablePart X ℱ μ n| ≤ᵐ[μ] g := by
  let A := predictablePart X ℱ μ
  let M := martingalePart X ℱ μ
  have hA_strong : StronglyAdapted ℱ A := by
    simpa [A] using (stronglyAdapted_predictablePart' : StronglyAdapted ℱ A)
  obtain ⟨R, hR⟩ := hX_UI.2
  have hA_meas : ∀ n, Measurable (A n) := by
    intro n
    exact ((hA_strong n).mono (ℱ.le n)).measurable
  have hA_nonpos : ∀ n, A n ≤ᵐ[μ] 0 :=
    predictablePart_nonpos_ae hX
  have hB_nonneg : ∀ n, 0 ≤ᵐ[μ] fun ω ↦ -A n ω := by
    intro n
    -- The predictable part is a.s. nonpositive, so its negative is a.s. nonnegative.
    filter_upwards [hA_nonpos n] with ω hω
    exact neg_nonneg.mpr hω
  have hB_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ ENNReal.ofReal (-A n ω) := by
    -- Negating the a.s. antitone predictable part produces an a.s. monotone increasing family.
    filter_upwards [supermartingale_ae_antitone_predictablePart hX] with ω hω
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (hω hij))
  have hM : Martingale M ℱ μ := martingale_martingalePart hX.stronglyAdapted hX.integrable
  have hM0 : M 0 = X 0 := by
    -- At time `0`, the predictable part vanishes.
    ext ω
    simp [M, martingalePart, predictablePart_zero]
  have hA_int : ∀ n, Integrable (A n) μ := by
    intro n
    -- Each deterministic predictable value is a finite sum of conditional expectations.
    dsimp [A, predictablePart]
    rw [show (∑ i ∈ Finset.range n, μ[X (i + 1) - X i | ℱ i]) =
        (fun ω ↦ ∑ i ∈ Finset.range n, μ[X (i + 1) - X i | ℱ i] ω) by
      ext ω
      simp [Finset.sum_apply]]
    exact integrable_finset_sum (Finset.range n) fun i _ ↦ (integrable_condExp : Integrable
      (μ[X (i + 1) - X i | ℱ i]) μ)
  have hB_int : ∀ n, Integrable (fun ω ↦ -A n ω) μ := by
    intro n
    exact (hA_int n).neg
  have hX_l1_bound : ∀ n, ∫ ω, |X n ω| ∂μ ≤ R := by
    intro n
    -- Convert the uniform `eLpNorm` bound from uniform integrability into a real `L¹` bound.
    have hRn := hR n
    rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)] at hRn
    exact_mod_cast hRn
  have hM_integral_eq : ∀ n, ∫ ω, M n ω ∂μ = ∫ ω, X 0 ω ∂μ := by
    intro n
    -- A martingale has constant expectations at deterministic times.
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
        symm
        simpa using hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      _ = ∫ ω, X 0 ω ∂μ := by simp [hM0]
  have hB_integral_le : ∀ n, ∫ ω, -A n ω ∂μ ≤ (2 : ℝ) * R := by
    intro n
    -- Decompose `-A n` as `M n - X n` and bound the two expectations by the uniform `L¹` bound.
    have hsplit : (fun ω ↦ -A n ω) = M n - X n := by
      ext ω
      have hω : M n ω + A n ω = X n ω := by
        simpa [M, A] using congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
      change -A n ω = M n ω - X n ω
      linarith
    calc
      ∫ ω, -A n ω ∂μ = ∫ ω, M n ω ∂μ - ∫ ω, X n ω ∂μ := by
        rw [hsplit]
        exact integral_sub (hM.integrable n) (hX.integrable n)
      _ ≤ |∫ ω, M n ω ∂μ| + |∫ ω, X n ω ∂μ| := by
        have hleft : ∫ ω, M n ω ∂μ ≤ |∫ ω, M n ω ∂μ| := le_abs_self _
        have hright : -∫ ω, X n ω ∂μ ≤ |∫ ω, X n ω ∂μ| := by
          simpa using neg_le_abs (∫ ω, X n ω ∂μ)
        linarith
      _ = |∫ ω, X 0 ω ∂μ| + |∫ ω, X n ω ∂μ| := by rw [hM_integral_eq n]
      _ ≤ ∫ ω, |X 0 ω| ∂μ + ∫ ω, |X n ω| ∂μ := by
        gcongr
        · simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (X 0))
        · simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (X n))
      _ ≤ R + R := add_le_add (hX_l1_bound 0) (hX_l1_bound n)
      _ = (2 : ℝ) * R := by ring
  let G : Ω → ENNReal := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (-A n ω)
  have hG_meas : Measurable G := by
    -- The monotone envelope is measurable as a countable supremum of measurable functions.
    refine Measurable.iSup fun n ↦ ?_
    exact (hA_meas n).neg.ennreal_ofReal
  have hG_lintegral :
      ∫⁻ ω, G ω ∂μ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (-A n ω) ∂μ := by
    simpa [G] using MeasureTheory.lintegral_iSup'
      (fun n ↦ ((hA_meas n).neg.aemeasurable).ennreal_ofReal) hB_mono
  have hG_lintegral_le : ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal ((2 : ℝ) * R) := by
    -- Monotone convergence reduces the envelope bound to the deterministic-time integral bounds.
    rw [hG_lintegral]
    refine iSup_le fun n ↦ ?_
    have hnorm_eq :
        ∫⁻ ω, ENNReal.ofReal (-A n ω) ∂μ =
          ENNReal.ofReal (∫ ω, -A n ω ∂μ) := by
      have hnorm_integral :
          ENNReal.ofReal (∫ ω, ‖-A n ω‖ ∂μ) = ∫⁻ ω, ENNReal.ofReal (-A n ω) ∂μ := by
        calc
          ENNReal.ofReal (∫ ω, ‖-A n ω‖ ∂μ) = ∫⁻ ω, ‖-A n ω‖ₑ ∂μ := by
            exact ofReal_integral_norm_eq_lintegral_enorm (hB_int n)
          _ = ∫⁻ ω, ENNReal.ofReal (-A n ω) ∂μ := by
            rw [lintegral_enorm_of_ae_nonneg (hB_nonneg n)]
      have habs :
          ∫ ω, ‖-A n ω‖ ∂μ = ∫ ω, -A n ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hB_nonneg n] with ω hω
        simpa using (Real.norm_of_nonneg hω)
      calc
        ∫⁻ ω, ENNReal.ofReal (-A n ω) ∂μ = ENNReal.ofReal (∫ ω, ‖-A n ω‖ ∂μ) := by
          exact hnorm_integral.symm
        _ = ENNReal.ofReal (∫ ω, -A n ω ∂μ) := by rw [habs]
    rw [hnorm_eq]
    exact ENNReal.ofReal_le_ofReal (hB_integral_le n)
  have hG_ne_top : ∫⁻ ω, G ω ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt hG_lintegral_le ENNReal.ofReal_lt_top).ne
  let g : Ω → ℝ := fun ω ↦ (G ω).toReal
  have hg_int : Integrable g μ := by
    -- Finite `ℝ≥0∞`-mass of the envelope turns into integrability of its real-valued `toReal`.
    exact integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_ne_top
  have hG_lt_top : ∀ᵐ ω ∂μ, G ω < ⊤ := ae_lt_top hG_meas hG_ne_top
  refine ⟨g, hg_int, ?_⟩
  intro n
  -- Compare the deterministic predictable part with the `toReal` of the monotone envelope.
  filter_upwards [hA_nonpos n, hG_lt_top] with ω hω hGω
  have hle_enn : ENNReal.ofReal (-A n ω) ≤ G ω := by
    exact le_iSup (fun m ↦ ENNReal.ofReal (-A m ω)) n
  have hle : -A n ω ≤ g ω := by
    change -A n ω ≤ (G ω).toReal
    exact (ENNReal.ofReal_le_iff_le_toReal hGω.ne).1 hle_enn
  simpa [A, g, abs_of_nonpos hω] using hle

/-- The martingale part of a uniformly integrable supermartingale is
again uniformly integrable. -/
public theorem Supermartingale.uniformIntegrable_martingalePart
    (hX : Supermartingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ) :
    UniformIntegrable (martingalePart X ℱ μ) 1 μ := by
  obtain ⟨g, hg_int, hg_dom⟩ :=
    Supermartingale.exists_integrable_bound_predictablePart hX hX_UI
  have hA_strong : StronglyAdapted ℱ (predictablePart X ℱ μ) := by
    simpa using (stronglyAdapted_predictablePart' :
      StronglyAdapted ℱ (predictablePart X ℱ μ))
  have hA_UI : UniformIntegrable (predictablePart X ℱ μ) 1 μ := by
    -- Dominate the predictable part by one integrable envelope and apply the general UI transfer
    -- lemma for exponent `1`.
    have hconst : UniformIntegrable (fun _ : Unit ↦ g) 1 μ :=
      uniformIntegrable_const le_rfl (by simp) (memLp_one_iff_integrable.2 hg_int)
    refine hconst.of_ae_norm_le
      (fun n ↦ ((hA_strong n).mono (ℱ.le n)).aestronglyMeasurable) fun n ↦ ?_
    refine ⟨(), ?_⟩
    filter_upwards [hg_dom n] with ω hω
    simpa only [Real.norm_eq_abs, Pi.abs_apply] using hω.trans (le_abs_self (g ω))
  -- The martingale part is definitionally `X - predictablePart X ℱ μ`, so UI is stable under
  -- subtraction once the predictable part has been dominated.
  exact hX_UI.sub hA_UI le_rfl

end MeasureTheory
