module

public import Mathlib.Probability.Martingale.Centering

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

end MeasureTheory
