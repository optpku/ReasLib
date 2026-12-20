/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Modification
public import ReasLib.Probability.Process.Basic
public import ReasLib.Topology.Order.Interval
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Indistinguishability of right-continuous processes

Two almost surely right-continuous processes with values in a Hausdorff space
are indistinguishable if they agree almost surely at each time in a countable
right-dense set. Countability gives a common null set for agreement on those
times, and uniqueness of right limits extends agreement to the full paths.
In particular, right-continuous modifications on a real interval are
indistinguishable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory Set

universe u v w

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [TopologicalSpace E]

section

variable {I : Type w}

/-- Two functions continuous from the right at `t` agree there if they agree on the part
of `S` at or above `t` and `t` lies in the closure of that part. -/
private lemma eqAt_of_eqOnDenseRight_of_continuousWithinAt
    [Preorder I] [TopologicalSpace I] [T2Space E] {f g : I → E} {S : Set I} {t : I}
    (ht : t ∈ closure (Set.Ici t ∩ S))
    (hf : ContinuousWithinAt f (Set.Ici t) t)
    (hg : ContinuousWithinAt g (Set.Ici t) t)
    (hEq : Set.EqOn f g (Set.Ici t ∩ S)) :
    f t = g t := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hf' : ContinuousWithinAt f (Set.Ici t ∩ S) t := hf.mono inter_subset_left
  have hg' : ContinuousWithinAt g (Set.Ici t ∩ S) t := hg.mono inter_subset_left
  have hEq' : f =ᶠ[nhdsWithin t (Set.Ici t ∩ S)] g :=
    hEq.eventuallyEq_of_mem self_mem_nhdsWithin
  exact tendsto_nhds_unique' hne (hf'.congr' hEq') hg'

omit [TopologicalSpace E] in
/-- Indistinguishability of the restrictions to `S` gives pathwise agreement on `S`
outside a common measurable null set. -/
private lemma eqOn_of_areIndistinguishable_subtype
    (μ : Measure Ω) (X Y : I → Ω → E) (S : Set I)
    (hInd : AreIndistinguishable μ (fun s : S ↦ X s.1) (fun s : S ↦ Y s.1)) :
    ∃ N, MeasurableSet N ∧ μ N = 0 ∧
      ∀ ⦃ω⦄, ω ∉ N → Set.EqOn (fun t : I ↦ X t ω) (fun t : I ↦ Y t ω) S := by
  rcases hInd with ⟨N, hN_meas, hN_zero, hN_sub⟩
  refine ⟨N, hN_meas, hN_zero, ?_⟩
  intro ω hω t ht
  by_contra hneq
  exact hω ((hN_sub ⟨t, ht⟩) hneq)

/-- Processes with Hausdorff values and almost surely right-continuous full paths are
indistinguishable if they agree almost surely at each time of a countable set `S` and
every time `t` lies in the closure of the times in `S` at or above `t`. -/
theorem areIndistinguishable_of_aeEq_on_countable_right_dense
    [Preorder I] [TopologicalSpace I] [T2Space E]
    (μ : Measure Ω) (X Y : I → Ω → E) (S : Set I) (hS : S.Countable)
    (hDense : ∀ t : I, t ∈ closure (Set.Ici t ∩ S))
    (hXY : ∀ t ∈ S, X t =ᵐ[μ] Y t)
    (hX_rc : ∀ᵐ ω ∂μ, ∀ t : I, ContinuousWithinAt (processPath X ω) (Ici t) t)
    (hY_rc : ∀ᵐ ω ∂μ, ∀ t : I, ContinuousWithinAt (processPath Y ω) (Ici t) t) :
    AreIndistinguishable μ X Y := by
  have hInd : AreIndistinguishable μ (fun s : S ↦ X s.1) (fun s : S ↦ Y s.1) :=
    @areIndistinguishable_of_modifications_of_countable _ _ S _ μ _ _
      (fun s : S ↦ hXY s.1 s.2) hS.to_subtype
  obtain ⟨N, _, hN_zero, hN_eq⟩ := eqOn_of_areIndistinguishable_subtype μ X Y S hInd
  have hN_ae : ∀ᵐ ω ∂μ, ω ∉ N := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hN_zero
  have hPath : ∀ᵐ ω ∂μ, ∀ t : I, X t ω = Y t ω := by
    filter_upwards [hX_rc, hY_rc, hN_ae] with ω hX hY hω t
    have htEq := eqAt_of_eqOnDenseRight_of_continuousWithinAt (hDense t) (hX t) (hY t)
      (by
        intro s hs
        exact hN_eq hω hs.2)
    simpa only [processPath_apply] using htEq
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hPath)
  refine ⟨M, hM_meas, hM_zero, ?_⟩
  intro t ω hω
  exact hM_sub (fun h ↦ hω (h t))

end

variable {I : Set ℝ}

/-- Two modifications indexed by a real interval are indistinguishable if their values lie in
a Hausdorff space and each full sample path is almost surely continuous from the right within
the interval. -/
theorem indistinguishable_of_forall_aeEq_of_ordConnected_of_ae_rightContinuous
    [T2Space E]
    (μ : Measure Ω) (X Y : I → Ω → E)
    (hXY : AreModifications μ X Y) (hI : I.OrdConnected)
    (hX_rc : ∀ᵐ ω ∂μ, ∀ t : I, ContinuousWithinAt (processPath X ω) (Ici t) t)
    (hY_rc : ∀ᵐ ω ∂μ, ∀ t : I, ContinuousWithinAt (processPath Y ω) (Ici t) t) :
    AreIndistinguishable μ X Y := by
  obtain ⟨S, hS, hDense⟩ := hI.exists_countable_right_dense
  exact areIndistinguishable_of_aeEq_on_countable_right_dense μ X Y S hS hDense
    (fun t _ ↦ hXY t) hX_rc hY_rc

end ProbabilityTheory
