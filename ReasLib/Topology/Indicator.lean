/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limits and continuity of singleton indicators

A real-valued function that equals a fixed height at one real point and vanishes elsewhere
has limit zero along the punctured neighborhood of that point. It is continuous on the
complement of the singleton and is discontinuous at the singleton point whenever its height
is nonzero.
-/

public section

open Filter
open scoped Topology Rat

namespace Real

/-- A real singleton indicator tends to zero along the punctured neighborhood of its center. -/
lemma tendsto_indicator_singleton_punctured (a b : ℝ) :
    Tendsto (({a} : Set ℝ).indicator (fun _ => b)) (𝓝[≠] a) (𝓝 0) := by
  have heq : ({a} : Set ℝ).indicator (fun _ => b) =ᶠ[𝓝[≠] a] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Set.indicator_of_notMem hx _
  exact tendsto_const_nhds.congr' heq.symm

/-- A singleton indicator with nonzero real height is discontinuous at its center. -/
lemma not_continuousAt_indicator_singleton (a b : ℝ) (hb : b ≠ 0) :
    ¬ ContinuousAt (({a} : Set ℝ).indicator (fun _ => b)) a := by
  intro hcont
  have h := tendsto_nhds_unique
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_indicator_singleton_punctured a b)
  exact hb (by simpa using h)

/-- A real singleton indicator is continuous on the complement of its center. -/
lemma continuousOn_indicator_singleton_compl (a b : ℝ) :
    ContinuousOn (({a} : Set ℝ).indicator (fun _ => b)) ({a}ᶜ : Set ℝ) := by
  intro x hx
  have hfront : x ∉ frontier ({a} : Set ℝ) := by
    intro h
    exact hx (by simpa using frontier_subset_closure h)
  exact ((continuousOn_const : ContinuousOn (fun _ : ℝ => b) (interior {a})).continuousAt_indicator hfront).continuousWithinAt

end Real
