/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Wasserstein.Approximation
public import ReasLib.Probability.Wasserstein.Finite
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Kantorovich–Rubinstein duality

For probability measures with finite first moments on a complete second-countable
metric space, the extended 1-Wasserstein distance equals the supremum of signed
differences of integrals over real-valued 1-Lipschitz functions that vanish at a
fixed point. The proof uses finite-range approximations of the two measures and
duality on the resulting finite metric spaces.

On bounded spaces the first-moment condition is automatic and the test functions
can be used without fixing their value at a point. There is also a formulation
with bundled bounded continuous test functions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory BoundedContinuousFunction

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
variable [CompleteSpace E] [SecondCountableTopology E]

/-- On a complete second-countable metric space, the Kantorovich–Rubinstein formula identifies the
Wasserstein distance with the supremum of the signed integral difference over real-valued
1-Lipschitz tests vanishing at the anchor, provided both laws have finite first moments there. -/
public theorem wassersteinDistance_eq_sSup_lipschitz_of_integrableDist
    (x₀ : E) (P Q : ProbabilityMeasure E)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E)) :
    wassersteinDistance P Q =
      ENNReal.ofReal
        (sSup {r : ℝ | ∃ f : E → ℝ,
          f x₀ = 0 ∧
            LipschitzWith 1 f ∧
            r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}) := by
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ f : E → ℝ,
      f x₀ = 0 ∧
        LipschitzWith 1 f ∧
        r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}
  have hzero_mem : 0 ∈ dualSet := by
    exact ⟨fun _ ↦ 0, by simp, LipschitzWith.const' (K := 1) 0, by simp⟩
  have hdual_nonempty : dualSet.Nonempty := ⟨0, hzero_mem⟩
  have hdual_bdd : BddAbove dualSet := by
    refine ⟨(∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
      ∂((P.prod Q : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal, ?_⟩
    intro r hr
    rcases hr with ⟨f, hf₀, hfLip, rfl⟩
    -- Proof comment: weak duality against the ambient product coupling gives a uniform upper
    -- bound for every anchored ambient witness.
    exact lipschitzIntegralDifference_le_couplingCost
      (x₀ := x₀) (P := P) (Q := Q) (π := P.prod Q) (isCoupling_prod P Q)
      hf₀ hfLip hP hQ
  have hdual_nonneg : 0 ≤ sSup dualSet := by
    exact le_csSup hdual_bdd hzero_mem
  have hprodCost_lt :
      ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
          ∂((P.prod Q : ProbabilityMeasure (E × E)) : Measure (E × E)) < ∞ := by
    -- Proof comment: the product coupling has finite cost because the two first-moment
    -- hypotheses control `dist z.1 z.2` by the triangle inequality.
    exact
      (couplingDist_integrable_of_integrableDist
        (x₀ := x₀) (P := P) (Q := Q) (π := P.prod Q)
        (isCoupling_prod P Q) hP hQ).lintegral_lt_top
  have hW_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact ne_of_lt <| lt_of_le_of_lt
      (by
        rw [wassersteinDistance]
        exact sInf_le ⟨⟨P.prod Q, isCoupling_prod P Q⟩, rfl⟩)
      hprodCost_lt
  have hdual_le : ENNReal.ofReal (sSup dualSet) ≤ wassersteinDistance P Q := by
    have hsSup_le :
        sSup dualSet ≤ (wassersteinDistance P Q).toReal := by
      refine csSup_le hdual_nonempty ?_
      intro r hr
      rcases hr with ⟨f, hf₀, hfLip, rfl⟩
      have hcost_le :
          ENNReal.ofReal
              (∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)) ≤
            wassersteinDistance P Q := by
        rw [wassersteinDistance]
        refine le_sInf ?_
        rintro _ ⟨π, rfl⟩
        have hπcost_lt :
            ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
                ∂(((π.1 : ProbabilityMeasure (E × E))) : Measure (E × E)) < ∞ := by
          exact
            (couplingDist_integrable_of_integrableDist
              (x₀ := x₀) (P := P) (Q := Q) (π := π.1) π.2 hP hQ).lintegral_lt_top
        exact
          (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hπcost_lt)).2
            (lipschitzIntegralDifference_le_couplingCost
              (x₀ := x₀) (P := P) (Q := Q) (π := π.1) π.2 hf₀ hfLip hP hQ)
      exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).1 hcost_le
    exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).2 hsSup_le
  by_cases hle : wassersteinDistance P Q ≤ ENNReal.ofReal (sSup dualSet)
  · exact le_antisymm hle hdual_le
  · have hsSup_lt :
        sSup dualSet < (wassersteinDistance P Q).toReal := by
      exact lt_of_not_ge fun hsSup_ge ↦
        hle ((ENNReal.le_ofReal_iff_toReal_le hW_ne_top hdual_nonneg).2 hsSup_ge)
    let ε : ℝ := ((wassersteinDistance P Q).toReal - sSup dualSet) / 4
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨t, htfin, hx₀t, ρ, hρmeas, hρx₀, hErrP, hErrQ⟩ :=
      existsFiniteRangeRepresentativeWithSmallMeanError x₀ P Q hP hQ hε
    let Pρ : ProbabilityMeasure t := P.map ρ
    let Qρ : ProbabilityMeasure t := Q.map ρ
    let errReal : ℝ :=
      ∫ x, dist x (ρ x).1 ∂(P : Measure E) +
        ∫ x, dist x (ρ x).1 ∂(Q : Measure E)
    let finiteDualSet : Set ℝ :=
      {r : ℝ | ∃ g : t → ℝ,
        g ⟨x₀, hx₀t⟩ = 0 ∧
          LipschitzWith 1 g ∧
          r = ∫ x, g x ∂((Pρ : ProbabilityMeasure t) : Measure t) -
            ∫ x, g x ∂((Qρ : ProbabilityMeasure t) : Measure t)}
    have hErrNonneg : 0 ≤ errReal := by
      dsimp [errReal]
      have hPnonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(P : Measure E) := by
        exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
      have hQnonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(Q : Measure E) := by
        exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
      linarith
    have hquantized :
        wassersteinDistance P Q ≤ ENNReal.ofReal (sSup dualSet + errReal + errReal) := by
      have hstep₁ :
          wassersteinDistance P Q ≤ wassersteinDistance Pρ Qρ + ENNReal.ofReal errReal := by
        simpa [Pρ, Qρ, errReal] using
          wassersteinDistance_le_mapRepresentative_addError
            (x₀ := x₀) (P := P) (Q := Q) (htfin := htfin)
            (ρ := ρ) hρmeas hP hQ
      have hstep₂ :
          wassersteinDistance Pρ Qρ ≤ ENNReal.ofReal (sSup finiteDualSet) := by
        simpa [Pρ, Qρ, finiteDualSet] using
          finiteSubtype_wassersteinDistance_le_dual
            (htfin := htfin) (a₀ := ⟨x₀, hx₀t⟩) (P := Pρ) (Q := Qρ)
      have hstep₃ :
          ENNReal.ofReal (sSup finiteDualSet) ≤
            ENNReal.ofReal (sSup dualSet) + ENNReal.ofReal errReal := by
        simpa [Pρ, Qρ, finiteDualSet, dualSet, errReal] using
          mapRepresentativeDual_le_dual_addError
            (x₀ := x₀) (P := P) (Q := Q) (htfin := htfin) (hx₀t := hx₀t)
            (ρ := ρ) hρmeas hρx₀ hP hQ
      calc
        wassersteinDistance P Q ≤ wassersteinDistance Pρ Qρ + ENNReal.ofReal errReal := hstep₁
        _ ≤ ENNReal.ofReal (sSup finiteDualSet) + ENNReal.ofReal errReal := by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hstep₂ (ENNReal.ofReal errReal)
        _ ≤ (ENNReal.ofReal (sSup dualSet) + ENNReal.ofReal errReal) +
              ENNReal.ofReal errReal := by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hstep₃ (ENNReal.ofReal errReal)
        _ = ENNReal.ofReal (sSup dualSet + errReal + errReal) := by
          calc
            (ENNReal.ofReal (sSup dualSet) + ENNReal.ofReal errReal) +
                ENNReal.ofReal errReal =
                ENNReal.ofReal (sSup dualSet + errReal) + ENNReal.ofReal errReal := by
              rw [← ENNReal.ofReal_add hdual_nonneg hErrNonneg]
            _ = ENNReal.ofReal ((sSup dualSet + errReal) + errReal) := by
              rw [← ENNReal.ofReal_add (add_nonneg hdual_nonneg hErrNonneg) hErrNonneg]
            _ = ENNReal.ofReal (sSup dualSet + errReal + errReal) := by
              ring
    have hquantized_real :
        (wassersteinDistance P Q).toReal ≤ sSup dualSet + errReal + errReal := by
      exact
        (ENNReal.le_ofReal_iff_toReal_le hW_ne_top
          (by nlinarith [hdual_nonneg, hErrNonneg])).1 hquantized
    have hstrict :
        sSup dualSet + errReal + errReal < (wassersteinDistance P Q).toReal := by
      -- Proof comment: choosing the representative map with error below one quarter of the duality
      -- gap leaves enough room to contradict the negated target inequality after two error terms.
      have hgap : 0 < (wassersteinDistance P Q).toReal - sSup dualSet := sub_pos.mpr hsSup_lt
      have hErrHalf :
          errReal < ((wassersteinDistance P Q).toReal - sSup dualSet) / 2 := by
        dsimp [ε, errReal] at hErrP hErrQ ⊢
        nlinarith
      have hErrGap :
          errReal + errReal < (wassersteinDistance P Q).toReal - sSup dualSet := by
        linarith
      linarith
    exact False.elim ((not_lt_of_ge hquantized_real) hstrict)

variable [BoundedSpace E]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- On a bounded space, a real-valued `1`-Lipschitz function is
uniformly bounded by its value at one anchor plus the diameter of the space. -/
private theorem lipschitz_norm_le_anchor_add_diam
    (x₀ : E) {f : E → ℝ} (hf : LipschitzWith 1 f) :
    ∀ x, ‖f x‖ ≤ ‖f x₀‖ + Metric.diam (Set.univ : Set E) := by
  let C : ℝ := Metric.diam (Set.univ : Set E)
  have hUnivBounded : Bornology.IsBounded (Set.univ : Set E) := by
    simpa using (Bornology.isBounded_univ (α := E)).2 (show BoundedSpace E from inferInstance)
  intro x
  have hdist : dist (f x) (f x₀) ≤ dist x x₀ := by
    simpa using hf.dist_le_mul x x₀
  have hsub : ‖f x - f x₀‖ ≤ dist x x₀ := by
    simpa [Real.dist_eq] using hdist
  have hdiam : dist x x₀ ≤ C := by
    simpa [C] using Metric.dist_le_diam_of_mem hUnivBounded (by simp) (by simp)
  -- Proof comment: split `f x` into its anchored oscillation and the anchor value, then bound
  -- the oscillation by the diameter of the space.
  calc
    ‖f x‖ = ‖(f x - f x₀) + f x₀‖ := by ring_nf
    _ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_add_le _ _
    _ ≤ dist x x₀ + ‖f x₀‖ := add_le_add hsub le_rfl
    _ ≤ C + ‖f x₀‖ := add_le_add hdiam le_rfl
    _ = ‖f x₀‖ + Metric.diam (Set.univ : Set E) := by
      simp [C, add_comm]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- On a bounded space, every real-valued `1`-Lipschitz function has
bounded range. -/
private theorem lipschitz_isBounded_range
    (x₀ : E) {f : E → ℝ} (hf : LipschitzWith 1 f) :
    Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ?_
  refine ⟨‖f x₀‖ + Metric.diam (Set.univ : Set E), ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact lipschitz_norm_le_anchor_add_diam x₀ hf x

/-- On a bounded space, a real-valued `1`-Lipschitz function canonically
bundles to a bounded continuous function. -/
private def boundedContinuousOfLipschitz
    (x₀ : E) (f : E → ℝ) (hf : LipschitzWith 1 f) : E →ᵇ ℝ :=
  ⟨⟨f, hf.continuous⟩, Metric.isBounded_range_iff.1 (lipschitz_isBounded_range x₀ hf)⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- On a bounded space, every real-valued `1`-Lipschitz function is
integrable against every probability measure. -/
private theorem lipschitz_integrable_of_boundedSpace
    (x₀ : E) (μ : ProbabilityMeasure E) {f : E → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f (μ : Measure E) := by
  -- Proof comment: boundedness of the ambient space turns the pointwise Lipschitz estimate into
  -- a global bound, so the function is integrable under the finite probability measure `μ`.
  refine Integrable.of_bound hf.continuous.aestronglyMeasurable
      (‖f x₀‖ + Metric.diam (Set.univ : Set E)) ?_
  exact Filter.Eventually.of_forall (lipschitz_norm_le_anchor_add_diam x₀ hf)

/-- On a bounded Polish metric space, the Kantorovich--Rubinstein
formula expresses `wassersteinDistance P Q` as the dual supremum of the signed integral
difference over real-valued `1`-Lipschitz test functions. -/
public theorem wassersteinDistance_eq_sSup_lipschitz
    (P Q : ProbabilityMeasure E) :
    wassersteinDistance P Q =
      ENNReal.ofReal
        (sSup {r : ℝ | ∃ f : E → ℝ,
          LipschitzWith 1 f ∧
            r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}) := by
  let x₀ : E := Classical.choice P.nonempty
  have hP : Integrable (fun x ↦ dist x x₀) (P : Measure E) := by
    -- Proof comment: on a bounded space, the distance to the chosen anchor is uniformly bounded
    -- by the diameter of the whole space.
    refine Integrable.of_bound (by fun_prop) (Metric.diam (Set.univ : Set E)) ?_
    have hUnivBounded : Bornology.IsBounded (Set.univ : Set E) := by
      simpa using (Bornology.isBounded_univ (α := E)).2 (show BoundedSpace E from inferInstance)
    refine Filter.Eventually.of_forall ?_
    intro x
    have hdiam :
        dist x x₀ ≤ Metric.diam (Set.univ : Set E) := by
      exact Metric.dist_le_diam_of_mem hUnivBounded (by simp) (by simp)
    simpa [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg : 0 ≤ dist x x₀)] using hdiam
  have hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E) := by
    -- Proof comment: the same bounded-diameter estimate gives the first moment bound for `Q`.
    refine Integrable.of_bound (by fun_prop) (Metric.diam (Set.univ : Set E)) ?_
    have hUnivBounded : Bornology.IsBounded (Set.univ : Set E) := by
      simpa using (Bornology.isBounded_univ (α := E)).2 (show BoundedSpace E from inferInstance)
    refine Filter.Eventually.of_forall ?_
    intro x
    have hdiam :
        dist x x₀ ≤ Metric.diam (Set.univ : Set E) := by
      exact Metric.dist_le_diam_of_mem hUnivBounded (by simp) (by simp)
    simpa [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg : 0 ≤ dist x x₀)] using hdiam
  rw [wassersteinDistance_eq_sSup_lipschitz_of_integrableDist x₀ P Q hP hQ]
  -- Proof comment: the anchored and unanchored dual witness sets coincide after subtracting the
  -- anchor value, because constants cancel in the integral difference.
  congr 1
  have hset :
      {r : ℝ | ∃ f : E → ℝ, f x₀ = 0 ∧ LipschitzWith 1 f ∧
          r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)} =
        {r : ℝ | ∃ f : E → ℝ, LipschitzWith 1 f ∧
          r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)} := by
    ext r
    constructor
    · rintro ⟨f, -, hfLip, rfl⟩
      exact ⟨f, hfLip, rfl⟩
    · rintro ⟨f, hfLip, rfl⟩
      let g : E → ℝ := fun x ↦ f x - f x₀
      have hPf : Integrable f (P : Measure E) := lipschitz_integrable_of_boundedSpace x₀ P hfLip
      have hQf : Integrable f (Q : Measure E) := lipschitz_integrable_of_boundedSpace x₀ Q hfLip
      have hgLip : LipschitzWith 1 g := by
        simpa [g] using hfLip.sub (LipschitzWith.const (f x₀))
      have hPg : Integrable g (P : Measure E) := lipschitz_integrable_of_boundedSpace x₀ P hgLip
      have hQg : Integrable g (Q : Measure E) := lipschitz_integrable_of_boundedSpace x₀ Q hgLip
      have hPg_eq : ∫ x, g x ∂(P : Measure E) = ∫ x, f x ∂(P : Measure E) - f x₀ := by
        -- Proof comment: subtracting the anchor value shifts the expectation by the same constant.
        calc
          ∫ x, g x ∂(P : Measure E) = ∫ x, (f x + (-f x₀)) ∂(P : Measure E) := by
            simp [g, sub_eq_add_neg]
          _ = ∫ x, f x ∂(P : Measure E) + ∫ x, (-f x₀) ∂(P : Measure E) := by
            rw [integral_add hPf (integrable_const (-f x₀))]
          _ = ∫ x, f x ∂(P : Measure E) - f x₀ := by
            rw [MeasureTheory.integral_const]
            simp [probReal_univ, sub_eq_add_neg]
      have hQg_eq : ∫ x, g x ∂(Q : Measure E) = ∫ x, f x ∂(Q : Measure E) - f x₀ := by
        -- Proof comment: the same constant-cancellation identity holds for `Q`.
        calc
          ∫ x, g x ∂(Q : Measure E) = ∫ x, (f x + (-f x₀)) ∂(Q : Measure E) := by
            simp [g, sub_eq_add_neg]
          _ = ∫ x, f x ∂(Q : Measure E) + ∫ x, (-f x₀) ∂(Q : Measure E) := by
            rw [integral_add hQf (integrable_const (-f x₀))]
          _ = ∫ x, f x ∂(Q : Measure E) - f x₀ := by
            rw [MeasureTheory.integral_const]
            simp [probReal_univ, sub_eq_add_neg]
      have hdiff :
          ∫ x, g x ∂(P : Measure E) - ∫ x, g x ∂(Q : Measure E) =
            ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) := by
        linarith
      exact ⟨g, by simp [g], hgLip, hdiff.symm⟩
  simp [hset]

/-- The bounded-continuous-function version of the
Kantorovich--Rubinstein dual formula on a bounded Polish metric space. -/
public theorem wassersteinDistance_eq_sSup_boundedContinuous_lipschitz
    (P Q : ProbabilityMeasure E) :
    wassersteinDistance P Q =
      ENNReal.ofReal
        (sSup {r : ℝ | ∃ f : E →ᵇ ℝ,
          LipschitzWith 1 f ∧
            r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}) := by
  let x₀ : E := Classical.choice P.nonempty
  rw [wassersteinDistance_eq_sSup_lipschitz P Q]
  -- Proof comment: on a bounded space, bundling and unbundling bounded Lipschitz functions does
  -- not change either the Lipschitz constraint or the integral difference.
  congr 1
  have hset :
      {r : ℝ | ∃ f : E → ℝ, LipschitzWith 1 f ∧
          r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)} =
        {r : ℝ | ∃ f : E →ᵇ ℝ, LipschitzWith 1 f ∧
          r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)} := by
    ext r
    constructor
    · rintro ⟨f, hfLip, rfl⟩
      let g : E →ᵇ ℝ := boundedContinuousOfLipschitz x₀ f hfLip
      exact ⟨g, by simpa [g, boundedContinuousOfLipschitz] using hfLip, rfl⟩
    · rintro ⟨f, hfLip, rfl⟩
      exact ⟨fun x ↦ f x, by simpa using hfLip, rfl⟩
  simp [hset]

end ProbabilityTheory
