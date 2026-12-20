/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.MeasureTheory.Measure.Haar.RelativeIndex
import ReasLib.LinearAlgebra.Matrix.ClassicalInstances

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! General lemmas of measure and integration (textbook or folklore).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see ReasLib.NumberTheory.Adelic.QuotientMeasure.Unimodular).

This file defines cocompact subgroups, cutoff functions and orbit measures.
Integral formulas for compact open subgroups are in MeasureTheory.Measure.Haar.RelativeIndex. -/

open MeasureTheory Set

attribute [simp] lintegral_count withDensity_smul_measure ENNReal.tsum_prod' ENNReal.tsum_mul_left
  ENNReal.tsum_mul_right

variable {H X G} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H) (μ : Measure X)
  [Group G] (N : Subgroup G) [TopologicalSpace G]

/-- The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
γg in C with γ ∈ N. -/
@[to_additive] abbrev Subgroup.Cocpt := ∃ C, IsCompact C ∧ ∀ g, ∃ γ ∈ N, γ * g ∈ C

/-- The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
∈ G. -/
@[simp] abbrev Subgroup.FixesLeft {W} (F : G → W) := ∀ γ ∈ N, ∀ g, F (γ * g) = F g

/-- The property that β: X → [0, ∞] is measurable and ∫_H β(hx) dν(h) = 1 for every x in X. -/
@[to_additive IsAddCutoff] def IsCutoff β := Measurable β ∧ ∀ x : X, ∫⁻ h, β (h • x) ∂ν = 1

/-- The measure βμ on X for a chosen cutoff β of the action of (H, ν); integrating an
H-invariant function against it gives the integral over H\X. -/
@[to_additive addOrbitMeasure] noncomputable abbrev orbitMeasure :=
  μ.withDensity (Classical.epsilon (IsCutoff ν))

/-- The hypothesis that the action of H, with measure ν, on X admits a cutoff: a measurable
weight with integral one over each orbit. -/
@[to_additive HasAddCutoff] abbrev HasCutoff X [MeasurableSpace X] [SMul H X] := Fact
    (∃ β, IsCutoff (X := X) ν β)

@[to_additive] instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

@[to_additive] instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

/-- The measure `orbitMeasure` on G for counting measure on the subgroup N and μ on G: μ weighted by
a chosen cutoff, computing integrals over N\G. -/
@[to_additive] noncomputable abbrev Subgroup.qms [MeasurableSpace G]
    (μ : Measure G := by volume_tac) := orbitMeasure (@Measure.count N _) μ
