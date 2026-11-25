module

public import Mathlib.Probability.Martingale.OptionalStopping

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open Finset

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ mΩ}
variable {X : ℕ → Ω → ℝ}

/-- On a finite measure space, let `X` be a real-valued submartingale indexed by `ℕ`, and let `A`
be the event that its running maximum from time `0` through `n` reaches the strictly positive
threshold `threshold`. The product `threshold * μ.real A` is at most the integral of `X n` over
`A`, which in turn is at most the integral of `|X n|` over `A`. -/
public theorem submartingale_maximal_event_expectation_bounds
    (hX : Submartingale X ℱ μ) (n : ℕ) {threshold : ℝ}
    (hthreshold : 0 < threshold) :
    threshold *
        μ.real {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω} ≤
      ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        X n ω ∂μ ∧
    ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        X n ω ∂μ ≤
      ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        |X n ω| ∂μ := by
  let A : Set Ω := {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω}
  let τ : Ω → ℕ := fun ω ↦ hittingBtwn X {y : ℝ | threshold ≤ y} 0 n ω
  let τs : Ω → ℕ∞ := fun ω ↦ (τ ω : ℕ∞)
  have hA : MeasurableSet A := by
    exact measurableSet_le measurable_const <|
      measurable_range_sup'' fun k _ ↦ (hX.stronglyMeasurable k).measurable.le (ℱ.le k)
  have hτ : IsStoppingTime ℱ τs :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτ_le : ∀ ω, τs ω ≤ n := by
    intro ω
    have hω : hittingBtwn X {y : ℝ | threshold ≤ y} 0 n ω ≤ n := hittingBtwn_le ω
    change ((τ ω : ℕ∞) ≤ n)
    exact_mod_cast hω
  have hstopped_integrable := hX.integrable_stoppedValue hτ hτ_le
  have hleft_stopped :
      threshold * μ.real A ≤ ∫ ω in A, stoppedValue X τs ω ∂μ := by
    refine setIntegral_ge_of_const_le_real hA (measure_ne_top μ A) ?_
      hstopped_integrable.integrableOn
    intro ω hω
    change threshold ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω) at hω
    simp_rw [le_sup'_iff, mem_range, Nat.lt_succ_iff] at hω
    change stoppedValue X τs ω ∈ Set.Ici threshold
    apply stoppedValue_hittingBtwn_mem
    simpa only [Set.mem_Icc, zero_le, true_and, Set.mem_Ici] using hω
  have hcomplement_eq :
      ∫ ω in Aᶜ, stoppedValue X τs ω ∂μ = ∫ ω in Aᶜ, X n ω ∂μ := by
    apply setIntegral_congr_fun hA.compl
    intro ω hω
    change ¬ threshold ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω) at hω
    have hτ_eq_nat : τ ω = n := by
      classical
      simp only [τ, hittingBtwn, Set.mem_setOf_eq, ite_eq_right_iff, forall_exists_index, and_imp]
      intro m hm hmthreshold
      exact False.elim <| hω <|
        (le_sup'_iff _).2 ⟨m, mem_range.2 (Nat.lt_succ_of_le hm.2), hmthreshold⟩
    have hτ_eq : τs ω = n := by
      change ((τ ω : ℕ∞) = n)
      exact_mod_cast hτ_eq_nat
    simp [stoppedValue, hτ_eq]
  have hstopped_le_terminal :
      ∫ ω in A, stoppedValue X τs ω ∂μ ≤ ∫ ω in A, X n ω ∂μ := by
    have hmono : μ[stoppedValue X τs] ≤ μ[X n] := by
      rw [← stoppedValue_const X n]
      exact hX.expected_stoppedValue_mono hτ (isStoppingTime_const ℱ n) hτ_le
        (N := n) (fun _ ↦ le_rfl)
    rw [← integral_add_compl hA hstopped_integrable, ← integral_add_compl hA (hX.integrable n),
      hcomplement_eq] at hmono
    exact le_of_add_le_add_right hmono
  constructor
  · exact hleft_stopped.trans hstopped_le_terminal
  · refine setIntegral_mono_on
      (hX.integrable n).integrableOn (hX.integrable n).norm.integrableOn hA ?_
    intro ω _
    exact le_abs_self (X n ω)
