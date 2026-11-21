module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u v

section L2

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]

/-- Under a probability measure `P`, the conditional expectation of a square-integrable real
function `X` onto a sub-σ-algebra `ℱ` minimizes the extended L² error among square-integrable
real functions measurable with respect to `ℱ`. -/
theorem eLpNorm_sub_condExp_le {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hY_meas : Measurable[ℱ] Y) :
    eLpNorm (X - P[X | ℱ]) 2 P ≤ eLpNorm (X - Y) 2 P := by
  let X₂ := hX.toLp X
  let Y₂ := hY.toLp Y
  let U := @lpMeas Ω ℝ ℝ _ _ _ ℱ mΩ 2 P
  -- The L² conditional expectation is the orthogonal projection onto the measurable classes.
  let C : U := condExpL2 ℝ ℝ hℱ X₂
  have hY_mem : Y₂ ∈ U :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨Y, hY_meas.stronglyMeasurable, hY.coeFn_toLp⟩
  have hmin : ‖X₂ - (C : Lp ℝ 2 P)‖ = ⨅ Z : U, ‖X₂ - Z‖ := by
    apply (U.norm_eq_iInf_iff_inner_eq_zero C.property).2
    intro Z hZ
    have hZ_meas : AEStronglyMeasurable[ℱ] (Z : Ω → ℝ) P :=
      mem_lpMeas_iff_aestronglyMeasurable.mp hZ
    change inner ℝ (X₂ - (C : Lp ℝ 2 P)) Z = 0
    rw [inner_sub_left, show inner ℝ (C : Lp ℝ 2 P) Z = inner ℝ X₂ Z from
      inner_condExpL2_eq_inner_fun hℱ X₂ Z hZ_meas, sub_self]
  have hproj : ‖X₂ - (C : Lp ℝ 2 P)‖ ≤ ‖X₂ - Y₂‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨Y₂, hY_mem⟩ : U)
  have hdist : edist X₂ (C : Lp ℝ 2 P) ≤ edist X₂ Y₂ := by
    simpa only [Lp.edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hproj
  -- Transport the distance bound from L² classes to the original functions.
  have hC : ((C : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] P[X | ℱ] :=
    hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hℱ
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae (hX.coeFn_toLp.sub hC),
    eLpNorm_congr_ae (hX.coeFn_toLp.sub hY.coeFn_toLp)] at hdist
  exact hdist

end L2

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [mS : MeasurableSpace S]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Ω → ℝ} {Y : Ω → S}

/-- For a probability measure `P`, an integrable real-valued function `X`, and a measurable
map `Y`, the conditional expectation of `X` given `Y` is taken with respect to `mS.comap Y`.
Its integral over any set measurable in that pullback σ-algebra equals the integral of `X`
over the same set. -/
theorem setIntegral_condExp_comap
    (hX : Integrable X P) (hY : Measurable Y) {s : Set Ω}
    (hs : MeasurableSet[mS.comap Y] s) :
    ∫ ω in s, P[X | mS.comap Y] ω ∂P = ∫ ω in s, X ω ∂P :=
  MeasureTheory.setIntegral_condExp hY.comap_le hX hs

end MeasureTheory
