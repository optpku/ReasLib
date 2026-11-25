module

public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import ReasLib.Analysis.Real.Sequence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Compact

public section

open Filter
open scoped BoundedContinuousFunction CompactlySupported Topology

namespace MeasureTheory

/-- On a Polish metric space with its Borel σ-algebra, Dirac masses at points that
eventually leave every compact set converge vaguely to the zero measure. -/
theorem radonMeasureVaguelyConvergesTo_dirac_zero_of_tendsto_cocompact
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    (x : ℕ → E) (hx : Tendsto x atTop (cocompact E)) :
    radonMeasureVaguelyConvergesTo (fun n ↦ Measure.dirac (x n)) 0 := by
  rw [radonMeasureVaguelyConvergesTo_iff]
  refine ⟨IsRadonMeasure.of_isFiniteMeasure_of_polishSpace 0,
    fun n ↦ IsRadonMeasure.of_isFiniteMeasure_of_polishSpace (Measure.dirac (x n)), ?_⟩
  intro f
  have hTest : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) :=
    (HasCompactSupport.is_zero_at_infty f.hasCompactSupport).comp hx
  simpa only [integral_dirac, integral_zero_measure] using hTest

/-- A compactly supported continuous real function vanishes at all sufficiently
large natural numbers. -/
private lemma eventually_eq_zero_natCast_of_compactSupport (f : C_c(ℝ, ℝ)) :
    ∀ᶠ n : ℕ in atTop, f (n : ℝ) = 0 := by
  have hCast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (cocompact ℝ) :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact
  have hOutside : ∀ᶠ x : ℝ in cocompact ℝ, x ∉ tsupport f :=
    f.hasCompactSupport.isCompact.compl_mem_cocompact
  exact (hCast.eventually hOutside).mono fun _ hn ↦ image_eq_zero_of_notMem_tsupport hn

/-- The integrals of a compactly supported continuous real function against the
Dirac masses at natural numbers tend to zero, since the function vanishes on a tail. -/
private lemma dirac_nat_testIntegrals_tendsto_zero (f : C_c(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂Measure.dirac (n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_eq_zero_natCast_of_compactSupport f] with n hn
  simpa only [integral_dirac] using hn.symm

/-- Dirac masses at natural numbers in the real line converge vaguely to the zero
measure. Each compactly supported continuous test function is eventually zero at
the evaluation points, so its Dirac integrals are eventually zero. -/
theorem radonMeasureVaguelyConvergesTo_dirac_natCast_zero :
    radonMeasureVaguelyConvergesTo (fun n : ℕ ↦ Measure.dirac (n : ℝ)) 0 := by
  rw [radonMeasureVaguelyConvergesTo_iff]
  refine ⟨IsRadonMeasure.of_isFiniteMeasure_of_polishSpace 0,
    fun n ↦ IsRadonMeasure.of_isFiniteMeasure_of_polishSpace (Measure.dirac (n : ℝ)), ?_⟩
  intro f
  simpa only [integral_zero_measure] using dirac_nat_testIntegrals_tendsto_zero f

/-- Integrating `x ↦ cos (π * x)` against the Dirac probability at a natural number
`n` gives `(-1)^n`. -/
private lemma integral_diracProba_nat_cosPi_eq_negOnePow (n : ℕ) :
    ∫ y, Real.cos (Real.pi * y) ∂((diracProba (n : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) =
      (-1 : ℝ) ^ n := by
  change (∫ y, Real.cos (Real.pi * y) ∂Measure.dirac (n : ℝ)) = (-1 : ℝ) ^ n
  rw [integral_dirac]
  simpa only [mul_comm] using Real.cos_nat_mul_pi n

/-- The sequence of Dirac probabilities at natural numbers in the real line has no
weak limit among finite measures. Its integrals against the bounded continuous
function `x ↦ cos (π * x)` alternate between `1` and `-1`. -/
theorem not_exists_tendsto_diracProba_toFiniteMeasure_natCast :
    ¬ ∃ μ : FiniteMeasure ℝ,
      Tendsto (fun n : ℕ ↦ (diracProba (n : ℝ)).toFiniteMeasure) atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  let cosPi : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ Real.cos (Real.pi * x))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      1
      (fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one (Real.pi * x))
  have hIntegral := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ cosPi
  have hDiracEval (n : ℕ) :
      (∫ y, cosPi y ∂(((diracProba (n : ℝ)).toFiniteMeasure : FiniteMeasure ℝ) : Measure ℝ)) =
        (-1 : ℝ) ^ n := by
    exact integral_diracProba_nat_cosPi_eq_negOnePow n
  simp only [hDiracEval] at hIntegral
  exact Real.not_exists_tendsto_neg_one_pow ⟨_, hIntegral⟩

/-- The real-indexed Dirac probabilities at points tending to positive infinity have
no weak limit among finite measures, since such a limit would also hold along the
natural-number subsequence. -/
theorem not_exists_tendsto_diracProba_toFiniteMeasure_real :
    ¬ ∃ μ : FiniteMeasure ℝ,
      Tendsto (fun x : ℝ ↦ (diracProba x).toFiniteMeasure) atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  exact not_exists_tendsto_diracProba_toFiniteMeasure_natCast
    ⟨μ, hμ.comp tendsto_natCast_atTop_atTop⟩

/-- The Dirac masses at natural numbers in the real line converge vaguely to zero,
and the real-indexed Dirac probabilities have no weak finite-measure limit as
their locations tend to positive infinity. -/
theorem dirac_natCast_vague_zero_and_dirac_real_no_weakLimit :
    radonMeasureVaguelyConvergesTo (fun n : ℕ ↦ Measure.dirac (n : ℝ)) 0 ∧
      ¬ ∃ μ : FiniteMeasure ℝ,
        Tendsto (fun x : ℝ ↦ (diracProba x).toFiniteMeasure) atTop (𝓝 μ) :=
  ⟨radonMeasureVaguelyConvergesTo_dirac_natCast_zero,
    not_exists_tendsto_diracProba_toFiniteMeasure_real⟩

end MeasureTheory
