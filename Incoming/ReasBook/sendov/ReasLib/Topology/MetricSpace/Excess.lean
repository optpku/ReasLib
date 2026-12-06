/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Topology.MetricSpace.Excess

/-!
# Directed excess in pseudometric spaces

This module records the directed excess and its compact-set and finite-set formulas.
-/

universe u

variable {α : Type u} [PseudoMetricSpace α]

/- sendov | ReasLib.Topology | HigherDerivativeSendov_2026.ReasLib.Topology.MetricSpace.Excess -/
#check (_root_.Metric.excess : Set α → Set α → ℝ)

#check (_root_.Metric.excess_le_iff :
  ∀ (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty)
    (hF : IsCompact F) (hneF : F.Nonempty) (r : ℝ),
    _root_.Metric.excess E F ≤ r ↔ ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r)

#check (_root_.Metric.excess_exists_max :
  ∀ (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty),
    ∃ x ∈ E, _root_.Metric.excess E F = _root_.Metric.infDist x F)

#check (_root_.Metric.excess_pair_singleton :
  ∀ a b c : α, _root_.Metric.excess {a, b} {c} = max (dist a c) (dist b c))
