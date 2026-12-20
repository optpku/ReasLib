/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.OrbitAverage
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional expectation by finite group averaging

For a finite group acting measurably and preserving a probability measure,
the orbit average of an integrable real observable agrees almost everywhere
with its conditional expectation onto the common invariant σ-algebra.
The orbit average is invariant and preserves the integral over every
invariant measurable set.
-/

public section

namespace MeasureTheory

universe u v

variable (G : Type u) [Group G] [Fintype G]
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [SMulInvariantMeasure G Ω P]

/-- The orbit average of a measurable representative of an integrable function agrees almost
everywhere with its conditional expectation onto the invariant σ-algebra. -/
private lemma orbitAverage_rep_ae_eq_condExp {X Xm : Ω → ℝ} (hX : Integrable X P)
    (hXm_ae : Xm =ᵐ[P] X) (hXm_meas : Measurable Xm) :
    orbitAverage G Xm =ᵐ[P]
      P[X | ⨅ g : G, MeasurableSpace.invariants (g • ·)] := by
  have hXm_int : Integrable Xm P := hX.congr hXm_ae.symm
  have hm : (⨅ g : G, MeasurableSpace.invariants (g • ·)) ≤ mΩ :=
    (iInf_le (fun g : G ↦ MeasurableSpace.invariants (g • ·)) (1 : G)).trans
      (MeasurableSpace.invariants_le ((1 : G) • ·))
  have hOrbitMeas :
      AEStronglyMeasurable[⨅ g : G, MeasurableSpace.invariants (g • ·)]
        (orbitAverage G Xm) P :=
    (measurable_orbitAverage_invariants G hXm_meas).aestronglyMeasurable
  have hOrbitInt : Integrable (orbitAverage G Xm) P :=
    integrable_orbitAverage G hXm_int
  -- Uniqueness of conditional expectation reduces the theorem to the set-integral identity.
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hX
    (fun s _ _ ↦ hOrbitInt.integrableOn) ?_ hOrbitMeas
  intro s hs _
  have hsMeas : MeasurableSet s := hm _ hs
  calc
    ∫ ω in s, orbitAverage G Xm ω ∂P = ∫ ω in s, Xm ω ∂P := by
      exact setIntegral_orbitAverage_eq G hXm_int hs
    _ = ∫ ω in s, X ω ∂P := by
      refine setIntegral_congr_ae hsMeas ?_
      filter_upwards [hXm_ae] with ω hω _
      exact hω

/-- On a probability space with a finite group action by measure-preserving
measurable maps, the conditional expectation of an integrable real-valued function onto the
sigma-algebra of sets invariant under every group element is almost surely its average over the
group orbit. -/
theorem condExp_ae_eq_orbitAverage
    {X : Ω → ℝ} (hX : Integrable X P) :
    P[X | ⨅ g : G, MeasurableSpace.invariants (g • ·)] =ᵐ[P]
      orbitAverage G X := by
  let Xm : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hXm_ae : Xm =ᵐ[P] X := (show X =ᵐ[P] Xm from hX.aestronglyMeasurable.ae_eq_mk).symm
  have hXm_meas : Measurable Xm := show Measurable Xm from hX.aestronglyMeasurable.measurable_mk
  -- Use a measurable representative to invoke conditional-expectation uniqueness, then transfer
  -- back to the original function by almost-everywhere equality of orbit averages.
  exact (orbitAverage_rep_ae_eq_condExp G hX hXm_ae hXm_meas).symm.trans
    (orbitAverage_congr_ae G hXm_ae)

end MeasureTheory
