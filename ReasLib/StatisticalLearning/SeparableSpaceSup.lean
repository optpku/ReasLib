/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2024 Kei Tsukamoto. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Kei Tsukamoto, Kazumi Kasaura, Naoto Onda, Sho sonoda, Yuma Mizuno, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import ReasLib.Topology.Order.ConditionalSupremum

/-!
# Suprema along a dense sequence

For a continuous function on a nonempty separable space, the values along the chosen dense
sequence determine the closure of its range and, under the stated order hypotheses, its supremum.
-/

universe u v

open TopologicalSpace

/-- The range of a continuous function on a nonempty separable space has the same closure as
the range of its values along the chosen dense sequence. -/
lemma closure_range_eq_closure_denseSeq {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) :
  closure (Set.range f) = closure (Set.range (f ∘ denseSeq X)) := by
  rw [Set.range_comp f (denseSeq X)]
  apply Set.Subset.antisymm
  · have : Dense (Set.range (denseSeq X)) := denseRange_denseSeq X
    have := hf.range_subset_closure_image_dense this
    exact closure_minimal this isClosed_closure
  · apply closure_mono
    exact Set.image_subset_range f (Set.range (denseSeq X))

/-- A continuous function with bounded-above range on a nonempty separable space has the same
supremum on the whole space as along the chosen dense sequence. -/
theorem separableSpaceSup_eq {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) (hf' : BddAbove (Set.range f)) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by
  have h := Dense.ciSup (denseRange_denseSeq X) hf hf'
  rw [iSup_range' f (denseSeq X)] at h
  exact h.symm

/-- A continuous real-valued function on a nonempty separable space has the same supremum on the
whole space as along the chosen dense sequence. If its range is unbounded above, so is its range
along the sequence, and both indexed suprema are zero. -/
theorem separableSpaceSup_eq_real {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {f : X → ℝ} (hf : Continuous f) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by
  have h := Dense.ciSup' (denseRange_denseSeq X) hf
  rw [iSup_range' f (denseSeq X)] at h
  exact h.symm

section TotallyBounded

variable {A : Type v} [PseudoMetricSpace A]

/-- Mathlib's chosen dense sequence in the subtype of a nonempty totally bounded set, using
the separability supplied by total boundedness. -/
noncomputable def denseSeqInTB {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    (n : ℕ) : ↥s :=
  @denseSeq ↥s _ hs.isSeparable.separableSpace hsne.to_subtype n

/-- The chosen sequence in a nonempty totally bounded set has dense range in its subtype. -/
theorem denseRange_denseSeqInTB {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty) :
    DenseRange (denseSeqInTB hs hsne) :=
  @denseRange_denseSeq ↥s _ hs.isSeparable.separableSpace hsne.to_subtype

/-- A real-valued function continuous on a nonempty totally bounded set has the same supremum
over the subtype and along its chosen dense sequence. -/
lemma sup_subtype_eq_iSup_denseSeq {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {f : A → ℝ} (hcont : Continuous (fun (t : ↥s) => f t.1)) :
    ⨆ (t : ↥s), f t.1 = ⨆ n : ℕ, f (denseSeqInTB hs hsne n).1 :=
  @separableSpaceSup_eq_real ↥s _ hs.isSeparable.separableSpace hsne.to_subtype _ hcont

/-- For each parameter of a family of real-valued functions continuous on a nonempty totally
bounded set, the supremum over the subtype equals the supremum along the same chosen sequence. -/
lemma sup_over_s_eq_iSup_denseSeq_pathwise {Ω : Type u}
    {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {X : A → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun (t : ↥s) => X t.1 ω)) :
    ∀ ω, (⨆ (t : ↥s), X t.1 ω) = ⨆ n : ℕ, X (denseSeqInTB hs hsne n).1 ω :=
  fun ω => sup_subtype_eq_iSup_denseSeq hs hsne (f := fun a => X a ω) (hcont ω)

end TotallyBounded
