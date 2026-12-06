/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.MeasureTheory.Function.LpDual

/-!
# Conjugate integrability of a representing density

Signed real powers give bounded tests that establish conjugate integrability of
a density representing a continuous real-linear `Lp` functional on unit indicators.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

#check (_root_.Real.dualPower : ℝ → ℝ → ℝ)

#check (_root_.Real.norm_dualPower :
  ∀ q t : ℝ, ‖Real.dualPower q t‖ = ‖t‖ ^ (q - 1))

#check (@_root_.Real.dualPower_mul :
  ∀ {q : ℝ}, 1 < q → ∀ t : ℝ, Real.dualPower q t * t = ‖t‖ ^ q)

#check (@_root_.Real.rpow_bound_of_le_mul_rpow :
  ∀ {I C p q : ℝ}, 0 ≤ I → 0 ≤ C → p.HolderConjugate q → I ≤ C * I ^ p⁻¹ → I ≤ C ^ q)

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.LpDual.ConverseHolder
   A measurable, integrable density representing a real Lp functional on unit indicators
   belongs to the Hölder-conjugate space.
-/
#check (@_root_.ContinuousLinearMap.memLp_conjugate_of_unitIndicator :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) {g : α → ℝ} (hgm : Measurable g) (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ),
      MemLp g q μ)

namespace VariationalRegularization.LpDual

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (p q : ENNReal) [Fact (1 ≤ p)]

/-- The RN density of a bounded `Lp` functional lies in the conjugate space.
Only bounded measurable tests are used before this membership is established. -/
theorem density_memLp_conjugate (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) {g : α → ℝ} (hgm : Measurable g) (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ) :
    MemLp g q μ :=
  _root_.ContinuousLinearMap.memLp_conjugate_of_unitIndicator μ p q hp hq hpq ℓ hgm hg hrep

end VariationalRegularization.LpDual
