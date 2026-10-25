/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-- The sup norm of a function on a set, defined as the supremum of `‖f x‖` over the set. -/
noncomputable def supNormOn {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β) : ℝ :=
  sSup ((fun x => ‖f x‖) '' s)

/-- The setwise sup norm is the real supremum of the image of the pointwise norm. -/
theorem supNormOn_def {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β) :
    supNormOn s f = sSup ((fun x => ‖f x‖) '' s) := rfl

/-- A pointwise norm is bounded by the setwise sup norm when the norm image is bounded above. -/
theorem norm_le_supNormOn {α β : Type*} [NormedAddCommGroup β]
    {s : Set α} {f : α → β} (hbdd : BddAbove ((fun x => ‖f x‖) '' s))
    {x : α} (hx : x ∈ s) : ‖f x‖ ≤ supNormOn s f :=
  le_csSup hbdd (Set.mem_image_of_mem (fun x => ‖f x‖) hx)

/-- On a compact set, each value of a continuous function has norm at most its setwise sup norm. -/
theorem IsCompact.norm_le_supNormOn {α β : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β] {s : Set α} (hs : IsCompact s) {f : α → β}
    (hf : ContinuousOn f s) {x : α} (hx : x ∈ s) : ‖f x‖ ≤ supNormOn s f :=
  _root_.norm_le_supNormOn (hs.image_of_continuousOn hf.norm).bddAbove hx

/-- Continuous summands on a compact set with summable setwise sup norms have uniformly convergent partial sums. -/
theorem tendstoUniformlyOn_tsum_nat_of_summable_supNormOn {α β : Type*}
    [TopologicalSpace α] [NormedAddCommGroup β] [CompleteSpace β]
    {s : Set α} (hs : IsCompact s) (f : ℕ → α → β)
    (hf : ∀ n, ContinuousOn (f n) s) (hsum : Summable (fun n => supNormOn s (f n))) :
    TendstoUniformlyOn (fun N x => (Finset.range N).sum (fun n => f n x))
      (fun x => tsum (fun n => f n x)) Filter.atTop s := by
  exact tendstoUniformlyOn_tsum_nat hsum (fun n x hx => hs.norm_le_supNormOn (hf n) hx)
