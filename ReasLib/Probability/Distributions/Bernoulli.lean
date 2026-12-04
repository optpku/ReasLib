/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Probability.Notation
import Mathlib.Tactic.Ring

/-!
# Bernoulli laws

A real random variable with the one-trial binomial law of parameter `q` is almost
surely zero or one. Its probability of being one and its expectation both equal
`q`, and its moment generating function at `t` is `1 + q * (exp t - 1)`.

For Bernoulli measures on `Bool`, an interior parameter gives positive mass to both
atoms and hence dominates every Bernoulli measure. At an endpoint, absolute
continuity requires equal parameters, while mutual singularity requires opposite
endpoints.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 5 and 7.
-/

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

open MeasureTheory.Measure

-- Proof sketch: when `0 < p < 1`, both atoms of `Bool` have positive `Ber_p`-mass, so every
-- `Ber_p`-null measurable set is empty and hence also `Ber_q`-null.
/-- A Bernoulli law with parameter in `(0,1)` has no nonempty null
sets. -/
private lemma bernoulliNullSet_eq_empty_of_zero_lt_one (p : NNReal) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) {s : Set Bool}
    (hs : (PMF.bernoulli p hp_lt_one.le).toMeasure s = 0) :
    s = ∅ := by
  -- Rewrite null sets as sets disjoint from the PMF support, then show the support is all of
  -- `Bool` when both Bernoulli atoms have positive mass.
  have hs_disjoint :
      Disjoint (PMF.bernoulli p hp_lt_one.le).support s := by
    exact
      (PMF.toMeasure_apply_eq_zero_iff (p := PMF.bernoulli p hp_lt_one.le)
        (hs := MeasurableSet.of_discrete)).mp hs
  have hsupport : (PMF.bernoulli p hp_lt_one.le).support = Set.univ := by
    ext b
    cases b <;> simp [PMF.support_bernoulli, hp_pos.ne', hp_lt_one.ne]
  rw [hsupport] at hs_disjoint
  exact Set.eq_empty_iff_forall_notMem.2 fun b hb ↦
    Set.disjoint_left.mp hs_disjoint (Set.mem_univ b) hb

/-- If `p ∈ (0,1)`, then every Bernoulli law `Ber_q` is absolutely
continuous with respect to `Ber_p`. -/
theorem bernoulli_absolutelyContinuous_of_mem_Ioo (p q : NNReal) (hq : q ≤ 1)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    (PMF.bernoulli q hq).toMeasure ≪ (PMF.bernoulli p hp_lt_one.le).toMeasure := by
  refine AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  -- A `Ber_p`-null set is empty, so its `Ber_q`-mass vanishes as well.
  have hs_empty := bernoulliNullSet_eq_empty_of_zero_lt_one p hp_pos hp_lt_one hs
  simpa [hs_empty]

-- Proof sketch: if `p` is `0` or `1`, then `Ber_p` is a Dirac mass; absolute continuity of
-- `Ber_q` with respect to this Dirac measure forces `Ber_q` to be the same Dirac mass.
/-- If `p ∈ {0,1}`, then `Ber_q ≪ Ber_p` holds exactly when `q = p`. -/
theorem bernoulli_absolutelyContinuous_iff_of_endpoint (p q : NNReal) (hq : q ≤ 1)
    (hp_extreme : p = 0 ∨ p = 1) :
    (PMF.bernoulli q hq).toMeasure ≪
      (PMF.bernoulli p (by rcases hp_extreme with rfl | rfl <;> simp)).toMeasure ↔ q = p := by
  rcases hp_extreme with rfl | rfl
  · constructor
    · intro h
      -- Test absolute continuity on the atom `{true}`, which has zero mass for `Ber_0`.
      have htrue_zero : (PMF.bernoulli q hq).toMeasure ({true} : Set Bool) = 0 := by
        refine h ?_
        simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 0 (by simp)) true
            (measurableSet_singleton true))
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at htrue_zero
      simpa [PMF.bernoulli_apply] using htrue_zero
    · intro hq_zero
      subst hq_zero
      -- Once the parameters agree, the measures are identical.
      exact AbsolutelyContinuous.rfl
  · constructor
    · intro h
      -- Test absolute continuity on the atom `{false}`, which has zero mass for `Ber_1`.
      have hfalse_zero : (PMF.bernoulli q hq).toMeasure ({false} : Set Bool) = 0 := by
        refine h ?_
        simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 1 (by simp)) false
            (measurableSet_singleton false))
      have hq_ge_one : (1 : NNReal) ≤ q := by
        by_contra hq_lt_one
        have hmass_pos : 0 < (PMF.bernoulli q hq).toMeasure ({false} : Set Bool) := by
          have : 0 < ((1 : NNReal) - q : NNReal) := tsub_pos_iff_lt.mpr (lt_of_not_ge hq_lt_one)
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
          simpa [PMF.bernoulli_apply] using this
        exact (ne_of_gt hmass_pos) hfalse_zero
      exact le_antisymm hq hq_ge_one
    · intro hq_one
      subst hq_one
      -- Once the parameters agree, the measures are identical.
      exact AbsolutelyContinuous.rfl

-- Proof sketch: for degenerate `Ber_p`, the only way for `Ber_q` and `Ber_p` to be supported on
-- disjoint atoms is for `Ber_q` to be the complementary Dirac measure, i.e. `q = 1 - p`.
/-- If `p ∈ {0,1}`, then `Ber_q` and `Ber_p` are singular exactly when
`q = 1 - p`. -/
theorem bernoulli_mutuallySingular_iff_of_endpoint (p q : NNReal) (hq : q ≤ 1)
    (hp_extreme : p = 0 ∨ p = 1) :
    (PMF.bernoulli q hq).toMeasure ⟂ₘ
      (PMF.bernoulli p (by rcases hp_extreme with rfl | rfl <;> simp)).toMeasure ↔ q = 1 - p := by
  rcases hp_extreme with rfl | rfl
  · constructor
    · intro h
      -- The `Ber_0` null-set witness must contain `false`, so `Ber_q` gives zero mass to
      -- `{false}` and therefore `q = 1`.
      have hfalse_mem : false ∈ h.nullSet := by
        by_contra hfalse_mem
        have hsubset : ({false} : Set Bool) ⊆ h.nullSetᶜ := by
          intro b hb
          have hb' : b = false := by simpa using hb
          simpa [hb'] using hfalse_mem
        have hfalse_zero :
            (PMF.bernoulli 0 (by simp)).toMeasure ({false} : Set Bool) = 0 := by
          exact measure_mono_null hsubset h.measure_compl_nullSet
        have hfalse_mass :
            (PMF.bernoulli 0 (by simp)).toMeasure ({false} : Set Bool) = 1 := by
          simpa [PMF.bernoulli_apply] using
            (PMF.toMeasure_apply_singleton (PMF.bernoulli 0 (by simp)) false
              (measurableSet_singleton false))
        have hfalse_pos :
            0 < (PMF.bernoulli 0 (by simp)).toMeasure ({false} : Set Bool) := by
          rw [hfalse_mass]
          simp
        exact (ne_of_gt hfalse_pos) hfalse_zero
      have hfalse_zero :
          (PMF.bernoulli q hq).toMeasure ({false} : Set Bool) = 0 := by
        exact measure_mono_null (Set.singleton_subset_iff.mpr hfalse_mem) h.measure_nullSet
      have hq_ge_one : (1 : NNReal) ≤ q := by
        by_contra hq_lt_one
        have hmass_pos : 0 < (PMF.bernoulli q hq).toMeasure ({false} : Set Bool) := by
          have : 0 < ((1 : NNReal) - q : NNReal) := tsub_pos_iff_lt.mpr (lt_of_not_ge hq_lt_one)
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
          simpa [PMF.bernoulli_apply] using this
        exact (ne_of_gt hmass_pos) hfalse_zero
      have hq_eq_one : q = 1 := le_antisymm hq hq_ge_one
      simpa using hq_eq_one
    · intro hq_one
      have hq_eq_one : q = 1 := by simpa using hq_one
      subst hq_eq_one
      -- The two Dirac masses live on complementary atoms, so use those atoms as the singularity
      -- partition.
      refine MutuallySingular.mk (s := ({false} : Set Bool)) (t := ({true} : Set Bool)) ?_ ?_ ?_
      · simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 1 (by simp)) false
            (measurableSet_singleton false))
      · simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 0 (by simp)) true
            (measurableSet_singleton true))
      · intro b _
        cases b <;> simp
  · constructor
    · intro h
      -- The `Ber_1` null-set witness must contain `true`, so `Ber_q` gives zero mass to
      -- `{true}` and therefore `q = 0`.
      have htrue_mem : true ∈ h.nullSet := by
        by_contra htrue_mem
        have hsubset : ({true} : Set Bool) ⊆ h.nullSetᶜ := by
          intro b hb
          have hb' : b = true := by simpa using hb
          simpa [hb'] using htrue_mem
        have htrue_zero :
            (PMF.bernoulli 1 (by simp)).toMeasure ({true} : Set Bool) = 0 := by
          exact measure_mono_null hsubset h.measure_compl_nullSet
        have htrue_mass :
            (PMF.bernoulli 1 (by simp)).toMeasure ({true} : Set Bool) = 1 := by
          simpa [PMF.bernoulli_apply] using
            (PMF.toMeasure_apply_singleton (PMF.bernoulli 1 (by simp)) true
              (measurableSet_singleton true))
        have htrue_pos :
            0 < (PMF.bernoulli 1 (by simp)).toMeasure ({true} : Set Bool) := by
          rw [htrue_mass]
          simp
        exact (ne_of_gt htrue_pos) htrue_zero
      have htrue_zero :
          (PMF.bernoulli q hq).toMeasure ({true} : Set Bool) = 0 := by
        exact measure_mono_null (Set.singleton_subset_iff.mpr htrue_mem) h.measure_nullSet
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at htrue_zero
      simpa [PMF.bernoulli_apply] using htrue_zero
    · intro hq_zero
      have hq_eq_zero : q = 0 := by simpa using hq_zero
      subst hq_eq_zero
      -- The two Dirac masses live on complementary atoms, so use those atoms as the singularity
      -- partition.
      refine MutuallySingular.mk (s := ({true} : Set Bool)) (t := ({false} : Set Bool)) ?_ ?_ ?_
      · simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 0 (by simp)) true
            (measurableSet_singleton true))
      · simpa [PMF.bernoulli_apply] using
          (PMF.toMeasure_apply_singleton (PMF.bernoulli 1 (by simp)) false
            (measurableSet_singleton false))
      · intro b _
        cases b <;> simp

end ProbabilityTheory
