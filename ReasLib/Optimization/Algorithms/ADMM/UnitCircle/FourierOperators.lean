module

public import ReasLib.Analysis.Fourier.Bilateral
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open MeasureTheory

noncomputable section

/-- The true discounted difference operator on bilateral square-summable sequences. -/
def difference (α : ℝ) (x : TimeSequence) : TimeSequence :=
  x - (α : ℂ) • delay 1 x

/-- The multiplier-normal operator `I + (γ−1)αS`. -/
def multiplierNormal (α γ : ℝ) (x : TimeSequence) : TimeSequence :=
  x + (((γ - 1) * α : ℝ) : ℂ) • delay 1 x

/-- Synthesis of the discounted bilateral difference is represented almost everywhere by
multiplication by the delay symbol at the oriented circle coordinate. -/
theorem transform_difference_ae (α : ℝ) (x : TimeSequence) :
    transform (difference α x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ delaySymbol α (circlePoint t) * transform x t) := by
  filter_upwards [transform_sub_ae x ((α : ℂ) • delay 1 x),
    transform_smul_ae (α : ℂ) (delay 1 x), transform_delay_ae 1 x] with t hsub hsmul hd
  change transform (x - (α : ℂ) • delay 1 x) t = _
  rw [hsub, hsmul, hd, delaySymbol, circlePoint_inv]
  ring

/-- The squared modulus of the synthesized discounted difference agrees almost everywhere
with the squared modulus of the synthesis multiplied by the delay symbol. -/
theorem residual_integrand_ae (α : ℝ) (x : TimeSequence) :
    (fun t ↦ Complex.normSq (transform (difference α x) t)) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ Complex.normSq (delaySymbol α (circlePoint t) * transform x t)) := by
  filter_upwards [transform_difference_ae α x] with t ht
  rw [ht]

/-- The squared modulus of the delay symbol times the Fourier synthesis of a bilateral
sequence is Haar integrable. -/
theorem residual_integrand_integrable (α : ℝ) (x : TimeSequence) :
    Integrable (fun t ↦ Complex.normSq (delaySymbol α (circlePoint t) * transform x t))
      AddCircle.haarAddCircle :=
  (transformed_normSq_integrable (difference α x)).congr (residual_integrand_ae α x)

/-- The Haar integral of the squared modulus of the delay symbol times the Fourier synthesis
equals the squared norm of the discounted bilateral difference. -/
theorem residual_integrand_integral (α : ℝ) (x : TimeSequence) :
    (∫ t : AddCircle (1 : ℝ),
      Complex.normSq (delaySymbol α (circlePoint t) * transform x t)
        ∂AddCircle.haarAddCircle) = ‖difference α x‖ ^ 2 := by
  rw [← integral_congr_ae (residual_integrand_ae α x), transformed_normSq_integral]

/-- Synthesis of the bilateral multiplier-normal operator is represented almost everywhere by
multiplication by the normal multiplier symbol at the oriented circle coordinate. -/
theorem transform_multiplierNormal_ae (α γ : ℝ) (x : TimeSequence) :
    transform (multiplierNormal α γ x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ multiplierSymbol α γ (circlePoint t) * transform x t) := by
  filter_upwards [transform_add_ae x ((((γ - 1) * α : ℝ) : ℂ) • delay 1 x),
    transform_smul_ae (((γ - 1) * α : ℝ) : ℂ) (delay 1 x),
    transform_delay_ae 1 x] with t hadd hsmul hd
  change transform (x + (((γ - 1) * α : ℝ) : ℂ) • delay 1 x) t = _
  rw [hadd, hsmul, hd, multiplierSymbol, circlePoint_inv]
  push_cast
  ring

/-- The two actual graph outputs in discounted state coordinates `(eta,w)`. -/
def pointSignal (α : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) : TimeSequence :=
  if b = 0 then s 0 + difference α (s 1) else s 0

/-- The corresponding two actual graph normals. -/
def normalSignal (α γ : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) : TimeSequence :=
  if b = 0 then -difference α (s 0) - multiplierNormal α γ (s 1)
  else multiplierNormal α γ (s 1)

/-- The two-component frequency state evaluates the Fourier synthesis of each time sequence
at the given circle point. -/
def frequencyState (s : Fin 2 → TimeSequence) (t : AddCircle (1 : ℝ)) : Fin 2 → ℂ :=
  fun i ↦ transform (s i) t

/-- The synthesis of each graph output agrees almost everywhere with the complex dot product
of its point row and the frequency state. -/
theorem transform_pointSignal_ae (α : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) :
    transform (pointSignal α s b) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ dotProduct (pointRow α (circlePoint t) b) (frequencyState s t)) := by
  fin_cases b
  · filter_upwards [transform_add_ae (s 0) (difference α (s 1)),
      transform_difference_ae α (s 1)] with t hadd hd
    change transform (s 0 + difference α (s 1)) t = _
    rw [hadd, hd]
    simp [pointRow, frequencyState, Fin.sum_univ_two, dotProduct]
  · exact Filter.Eventually.of_forall fun t ↦ by
      simp [pointSignal, pointRow, frequencyState, dotProduct]

/-- The synthesis of each graph normal agrees almost everywhere with the complex dot product
of its normal row and the frequency state. -/
theorem transform_normalSignal_ae (α γ : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) :
    transform (normalSignal α γ s b) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ dotProduct (normalRow α γ (circlePoint t) b) (frequencyState s t)) := by
  fin_cases b
  · filter_upwards [transform_sub_ae (-difference α (s 0)) (multiplierNormal α γ (s 1)),
      transform_neg_ae (difference α (s 0)), transform_difference_ae α (s 0),
      transform_multiplierNormal_ae α γ (s 1)] with t hsub hneg hd hm
    change transform (-difference α (s 0) - multiplierNormal α γ (s 1)) t = _
    rw [hsub, hneg, hd, hm]
    simp [normalRow, frequencyState, Fin.sum_univ_two, dotProduct, sub_eq_add_neg]
  · filter_upwards [transform_multiplierNormal_ae α γ (s 1)] with t hm
    simpa [normalSignal, normalRow, frequencyState, Fin.sum_univ_two, dotProduct] using hm

end

end ADMM.UnitCircle.Fourier
