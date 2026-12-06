/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Topology.MetricSpace.Excess

/-!
# Directed distance between sets

This module records the directed excess in pseudometric spaces, its radius
criterion for nonempty compact sets, its attainment on a nonempty compact
source, and its value from a pair to a singleton.
-/

@[expose] public section

universe u

variable {α : Type u} [PseudoMetricSpace α]

/- sendov | Sendov.Sharpness_Distance | HigherDerivativeSendov_2026.Sendov.Sharpness_Distance
Directed distance from a source set to a target set. -/
#check (Metric.excess : Set α → Set α → ℝ)

/- A directed-distance bound is a nearest-point bound on nonempty compact sets. -/
#check (Metric.excess_le_iff : ∀ (E F : Set α), IsCompact E → E.Nonempty →
  IsCompact F → F.Nonempty → ∀ r : ℝ,
    Metric.excess E F ≤ r ↔ ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r)

/- The directed supremum is attained on a nonempty compact source. -/
#check (Metric.excess_exists_max : ∀ (E F : Set α), IsCompact E → E.Nonempty →
  ∃ x ∈ E, Metric.excess E F = Metric.infDist x F)

/- Directed distance from a pair to a singleton is the larger distance. -/
#check (Metric.excess_pair_singleton : ∀ a b c : α,
  Metric.excess {a, b} {c} = max (dist a c) (dist b c))
