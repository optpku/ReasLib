/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import Mathlib.Dynamics.Ergodic.RadonNikodym

/-!
# Mutual singularity of distinct ergodic measures

Two ergodic probability measures for the same self-map either coincide or
are mutually singular. The proof uses Lebesgue decomposition and the fact
that an invariant measure absolutely continuous with respect to an ergodic
measure is a scalar multiple of it.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

open scoped MeasureTheory
open MeasureTheory

universe u

namespace Ergodic

-- Decompose Q into its absolutely continuous and singular parts relative to P.
-- The absolutely continuous part is invariant under τ, so ergodicity of Q makes it a scalar
-- multiple of Q. If the scalar is nonzero, Q is absolutely continuous with respect to P,
-- and probability normalization gives Q = P.
private theorem mutuallySingular_of_ne
    {Ω : Type u} [MeasurableSpace Ω] {τ : Ω → Ω} (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Ergodic τ P) (hQ : Ergodic τ Q) (hPQ : P ≠ Q) :
    P ⟂ₘ Q := by
  let Qac : Measure Ω := P.withDensity (Q.rnDeriv P)
  have hQac_pres : MeasurePreserving τ Qac Qac := by
    simpa [Qac] using hQ.toMeasurePreserving.withDensity_rnDeriv hP.toMeasurePreserving
  obtain ⟨c, hQac_eq⟩ :=
    hQ.eq_smul_of_absolutelyContinuous hQac_pres
      (Measure.withDensity_rnDeriv_le Q P).absolutelyContinuous
  rcases eq_or_ne c 0 with rfl | hc
  · have hQac_zero : P.withDensity (Q.rnDeriv P) = 0 := by
      change Qac = 0
      rw [hQac_eq, zero_smul]
    have hQsing : Q.singularPart P = Q := by
      simpa only [hQac_zero, zero_add] using Measure.rnDeriv_add_singularPart Q P
    exact ((Measure.singularPart_eq_self).mp hQsing).symm
  · have hQ_acP : Q ≪ P := by
      have hQ_Qac : Q ≪ c • Q := Measure.absolutelyContinuous_smul hc
      rw [← hQac_eq] at hQ_Qac
      exact hQ_Qac.trans <| withDensity_absolutelyContinuous P _
    exact False.elim <| hPQ <| (hP.eq_of_absolutelyContinuous hQ.toMeasurePreserving hQ_acP).symm

/-- If the same self-map `τ` is ergodic for probability measures `P` and `Q` on a
measurable space, then the measures either coincide or are mutually singular. -/
public theorem eq_or_mutuallySingular
    {Ω : Type u} [MeasurableSpace Ω] {τ : Ω → Ω} (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Ergodic τ P) (hQ : Ergodic τ Q) :
    P = Q ∨ P ⟂ₘ Q := by
  rcases eq_or_ne P Q with rfl | hPQ
  · exact Or.inl rfl
  · exact Or.inr <| mutuallySingular_of_ne P Q hP hQ hPQ

end Ergodic
