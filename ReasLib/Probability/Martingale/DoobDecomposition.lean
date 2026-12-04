/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith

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

end MeasureTheory
