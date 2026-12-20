/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.Probability.Distributions.RademacherSum
import Mathlib.Probability.IdentDistrib

/-!
# Finite moments of normalized Rademacher sums

For a sequence of independent symmetric signs, the normalized sum of the first `n`
coordinates has mean zero and, for `n ≠ 0`, variance one. These finite moments
provide the centering and scaling for Gaussian approximation via the central limit theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace RademacherApprox

/-! ### Independent Rademacher Sequence -/

variable (Ω : Type*) [MeasurableSpace Ω]

/-- A sequence of independent Rademacher random variables. -/
structure IndepRademacherSeq (P : ProbabilityMeasure Ω) where
  /-- The sequence of Rademacher random variables -/
  ε : ℕ → Ω → ℝ
  /-- Each ε_i is measurable -/
  measurable : ∀ i, Measurable (ε i)
  /-- Each ε_i is Rademacher -/
  isRademacher : ∀ i, (↑P : Measure Ω).map (ε i) = rademacherRealMeasure
  /-- The ε_i are independent -/
  indep : iIndepFun ε (↑P)
  /-- The ε_i are identically distributed -/
  ident : ∀ i, IdentDistrib (ε i) (ε 0) (↑P) (↑P)

variable {Ω} {P : ProbabilityMeasure Ω}

/-- Bundle a measurable family of jointly independent real Rademacher variables.
The common marginal law gives identical distribution with the zeroth coordinate. -/
def IndepRademacherSeq.ofIndependent (ε : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, (↑P : Measure Ω).map (ε i) = rademacherRealMeasure)
    (hindep : iIndepFun ε (↑P)) : IndepRademacherSeq Ω P where
  ε := ε
  measurable := hmeas
  isRademacher := hlaw
  indep := hindep
  ident i := ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, (hlaw i).trans (hlaw 0).symm⟩

/-! ### Main Properties of Rademacher Sum -/

/-- Rademacher random variables are bounded (taking values in {-1, 1}), hence integrable. -/
lemma IndepRademacherSeq.integrable (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    Integrable (seq.ε i) (↑P) := by
  have hlaw := hasLaw_rademacherRealMeasure_iff_map_eq.mpr (seq.isRademacher i)
  exact (memLp_two_of_hasLaw_rademacherRealMeasure (↑P : Measure Ω) hlaw).integrable (by norm_num)

/-- Rademacher random variables are bounded by 1 almost everywhere. -/
lemma IndepRademacherSeq.norm_le_one (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    ∀ᵐ ω ∂(↑P : Measure Ω), ‖seq.ε i ω‖ ≤ 1 := by
  have hlaw := hasLaw_rademacherRealMeasure_iff_map_eq.mpr (seq.isRademacher i)
  filter_upwards [ae_eq_one_or_neg_one_of_hasLaw_rademacherRealMeasure hlaw] with ω hω
  rcases hω with h | h <;> simp [h]

/-- The product of two Rademacher random variables is integrable. -/
lemma IndepRademacherSeq.integrable_mul (seq : IndepRademacherSeq Ω P) (i j : ℕ) :
    Integrable (fun ω => seq.ε i ω * seq.ε j ω) (↑P) :=
  Integrable.bdd_mul (seq.integrable j) (seq.integrable i).aestronglyMeasurable (seq.norm_le_one i)

/-- The normalized sum of the first `n` coordinates has mean zero. -/
theorem rademacherSum_expectation_zero (seq : IndepRademacherSeq Ω P) (n : ℕ) :
    ∫ ω, rademacherSum seq.ε n ω ∂(↑P) = 0 :=
  integral_rademacherSum_eq_zero n
    (fun i ↦ hasLaw_rademacherRealMeasure_iff_map_eq.mpr (seq.isRademacher i))

/-- For a nonempty prefix of an independent Rademacher sequence, the second moment of
the normalized sum minus the square of its mean is one. -/
theorem rademacherSum_variance_one (seq : IndepRademacherSeq Ω P) (n : ℕ) (hn : n ≠ 0) :
    ∫ ω, (rademacherSum seq.ε n ω) ^ 2 ∂(↑P) - (∫ ω, rademacherSum seq.ε n ω ∂(↑P)) ^ 2 = 1 := by
  have hlaw (i : Fin n) : HasLaw (seq.ε i) rademacherRealMeasure (↑P) :=
    hasLaw_rademacherRealMeasure_iff_map_eq.mpr (seq.isRademacher i)
  have hindep : Pairwise (fun i j : Fin n ↦ IndepFun (seq.ε i) (seq.ε j) (↑P)) :=
    fun _ _ hij ↦ seq.indep.indepFun (Fin.val_ne_of_ne hij)
  simpa only [variance_eq_sub (memLp_two_rademacherSum n hlaw), Pi.pow_apply] using
    variance_rademacherSum_eq_one n hn hlaw hindep

end RademacherApprox

end
