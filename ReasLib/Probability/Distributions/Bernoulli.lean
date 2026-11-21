module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Tactic.Ring

public section

open MeasureTheory
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)

/-- A real random variable with law `Bin(ℝ, 1, q)` is almost surely `0` or `1`. -/
lemma HasLaw.ae_eq_zero_or_one_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
  have hMeasZeroOrOne : Measurable fun x : ℝ ↦ x = 0 ∨ x = 1 := by
    fun_prop
  have htarget : ∀ᵐ x ∂(Bin(ℝ, 1, q)), x = 0 ∨ x = 1 := by
    have hNat : HasLaw (fun n : ℕ ↦ (n : ℝ)) (Bin(ℝ, 1, q)) (Bin(1, q)) := by
      refine ⟨?_, rfl⟩
      have hmeas : Measurable (fun n : ℕ ↦ (n : ℝ)) := by fun_prop
      exact hmeas.aemeasurable
    -- The one-trial binomial law on `ℕ` only charges `0` and `1`.
    have hModel : ∀ᵐ x : ℕ ∂(Bin(1, q)), (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
      have hle :
          ∀ᵐ x ∂(Bin(1, q)), x ≤ 1 :=
        ProbabilityTheory.ae_le_of_hasLaw_binomial (P := Bin(1, q)) (X := id)
          (p := q) (n := 1) HasLaw.id
      filter_upwards [hle] with x hx
      interval_cases x <;> simp
    exact (ProbabilityTheory.HasLaw.ae_iff (X := fun n : ℕ ↦ (n : ℝ))
      (μ := Bin(ℝ, 1, q)) (P := Bin(1, q)) hNat
      (p := fun x => x = 0 ∨ x = 1) hMeasZeroOrOne).1 hModel
  -- Transfer the `{0,1}`-valued statement from the model law to `Y`.
  exact (ProbabilityTheory.HasLaw.ae_iff (X := Y) (μ := Bin(ℝ, 1, q)) (P := P) hY
    (p := fun x => x = 0 ∨ x = 1) hMeasZeroOrOne).2 htarget

variable [IsProbabilityMeasure P] in
/-- A real random variable with law `Bin(ℝ, 1, q)` is integrable because it is
almost surely bounded by `1`. -/
lemma HasLaw.integrable_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    Integrable Y P := by
  -- The a.s. `{0,1}`-valued description gives the uniform `‖Y‖ ≤ 1` bound.
  refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
    hY.aemeasurable.aestronglyMeasurable ?_
  filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- On `{0, 1}`, the exponential kernel is affine. -/
private lemma exp_mul_eq_one_add_mul_of_zero_or_one {t x : ℝ} (hx : x = 0 ∨ x = 1) :
    Real.exp (t * x) = 1 + (Real.exp t - 1) * x := by
  rcases hx with rfl | rfl <;> simp [sub_eq_add_neg]

/-- The success event of a real one-trial binomial random variable has mass
`ENNReal.ofReal q`. -/
lemma HasLaw.measure_eq_one_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    P {ω | Y ω = 1} = ENNReal.ofReal (q : ℝ) := by
  have hBin : Bin(ℝ, 1, q) ({1} : Set ℝ) = ENNReal.ofReal (q : ℝ) := by
    calc
      Bin(ℝ, 1, q) ({1} : Set ℝ) = Bin(1, q) ({1} : Set ℕ) := by
        simpa only [Nat.cast_one] using
          (map_cast_binomial_singleton (R := ℝ) 1 1 q).trans (binomial_singleton 1 1 q).symm
      _ = ENNReal.ofReal (q : ℝ) := by
        rw [binomial_singleton]
        simp
  -- Rewrite the success event as the singleton mass of the pushforward law.
  calc
    P {ω | Y ω = 1} = P.map Y ({1} : Set ℝ) := by
      simpa [Set.preimage, Set.mem_setOf_eq] using
        (Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 1)).symm
    _ = Bin(ℝ, 1, q) ({1} : Set ℝ) := by
      rw [hY.map_eq]
    _ = ENNReal.ofReal (q : ℝ) := hBin

/-- A real random variable with law `Bin(ℝ, 1, q)` has expectation `q`. -/
lemma HasLaw.integral_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    P[Y] = (q : ℝ) := by
  have hEventNull : NullMeasurableSet {ω | Y ω = 1} P :=
    hY.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hIndicator :
      (fun ω ↦ Y ω) =ᵐ[P] Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
    rcases hω with h0 | h1
    · simp [Set.indicator, h0]
    · simp [Set.indicator, h1]
  -- On `{0,1}`, the variable is the indicator of its success event.
  calc
    P[Y] = ∫ ω, Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) ω ∂P := by
      exact integral_congr_ae hIndicator
    _ = P.real {ω | Y ω = 1} := by
      rw [MeasureTheory.integral_indicator₀ hEventNull, MeasureTheory.setIntegral_const]
      simp
    _ = (P {ω | Y ω = 1}).toReal := by
      rw [MeasureTheory.Measure.real_def]
    _ = (ENNReal.ofReal (q : ℝ)).toReal := by
      rw [HasLaw.measure_eq_one_of_binomial_one (P := P) hY]
    _ = (q : ℝ) := by
      exact ENNReal.toReal_ofReal q.2.1

variable [IsProbabilityMeasure P] in
/-- At every real parameter `t`, the moment generating function of a real random
variable with law `Bin(ℝ, 1, q)` is `1 + q (exp t - 1)`. -/
lemma HasLaw.mgf_of_binomial_one {Y : Ω → ℝ} {q : I} (t : ℝ)
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    mgf Y P t = 1 + (q : ℝ) * (Real.exp t - 1) := by
  have hY_int : Integrable Y P := HasLaw.integrable_of_binomial_one (P := P) hY
  -- Replace `exp (t * Y)` by its affine `{0,1}`-valued form and integrate termwise.
  rw [ProbabilityTheory.mgf]
  calc
    P[fun ω ↦ Real.exp (t * Y ω)] = P[fun ω ↦ 1 + (Real.exp t - 1) * Y ω] := by
      refine integral_congr_ae ?_
      filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
      simp [exp_mul_eq_one_add_mul_of_zero_or_one hω]
    _ = P[fun _ ↦ (1 : ℝ)] + (Real.exp t - 1) * P[Y] := by
      rw [integral_add (integrable_const _) (hY_int.const_mul _), integral_const_mul]
    _ = 1 + (Real.exp t - 1) * P[Y] := by
      simp
    _ = 1 + (q : ℝ) * (Real.exp t - 1) := by
      rw [HasLaw.integral_of_binomial_one (P := P) hY]
      ring

end ProbabilityTheory
