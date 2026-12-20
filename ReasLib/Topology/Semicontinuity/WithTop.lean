/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
public import ReasLib.Set.Indicator
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lower semicontinuity with an adjoined top element

A function into `WithTop β` is lower semicontinuous exactly when its
sublevel sets at thresholds in `β` are closed. When `β` has its order
topology, these conditions are also equivalent to closedness of the epigraph
formed using heights in `β`.

For `WithTop ℝ`-valued functions, lower semicontinuity is preserved by
pointwise addition, including addition of a continuous real-valued
perturbation. The extended-real indicator of a closed set is lower
semicontinuous, and the inclusion of `WithTop ℝ` into `EReal` preserves and
reflects lower semicontinuity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2, for the
  real-height characterizations and the closed-set indicator.
-/

open Set

namespace WithTop

variable {α β : Type*} [TopologicalSpace α] [LinearOrder β]

/-- A function into `WithTop β` is lower semicontinuous if and only if its sublevel sets
at every threshold in the base linear order `β` are closed. -/
public theorem lowerSemicontinuous_iff_isClosed_coe_sublevel_sets (f : α → WithTop β) :
    LowerSemicontinuous f ↔ ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β)) := by
  constructor
  · intro hf r
    exact hf.isClosed_preimage (r : WithTop β)
  · intro h
    refine lowerSemicontinuous_iff_isClosed_preimage.2 ?_
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    · rcases WithTop.ne_top_iff_exists.mp hy with ⟨r, rfl⟩
      exact h r

variable [TopologicalSpace β] [OrderTopology β]

/-- For a linear order `β` with its order topology, a function into `WithTop β` is lower
semicontinuous if and only if its epigraph at heights in `β` is closed in `α × β`. -/
public theorem lowerSemicontinuous_iff_isClosed_coe_epigraph (f : α → WithTop β) :
    LowerSemicontinuous f ↔ IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)} := by
  constructor
  · intro hf
    have hcont : Continuous (fun p : α × β ↦ (p.1, (p.2 : WithTop β))) :=
      continuous_fst.prodMk (WithTop.continuous_coe.comp continuous_snd)
    exact hf.isClosed_epigraph.preimage hcont
  · intro h
    refine (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f).2 ?_
    intro r
    have hcont : Continuous (fun x : α ↦ (x, r)) :=
      continuous_id.prodMk continuous_const
    exact h.preimage hcont

/-- For a function into `WithTop β`, where `β` has its linear order topology, the epigraph
in `α × β` is closed if and only if all sublevel sets at thresholds in `β` are closed. -/
public theorem isClosed_coe_epigraph_iff_isClosed_coe_sublevel_sets (f : α → WithTop β) :
    IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)} ↔
      ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β)) :=
  (lowerSemicontinuous_iff_isClosed_coe_epigraph f).symm.trans
    (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f)

/-- For a function into `WithTop β`, where `β` has its linear order topology, lower
semicontinuity, closedness of the epigraph in `α × β`, and closedness of every sublevel
set at a threshold in `β` are equivalent. -/
public theorem lowerSemicontinuous_tfae (f : α → WithTop β) :
    List.TFAE [
      LowerSemicontinuous f,
      IsClosed {p : α × β | f p.1 ≤ (p.2 : WithTop β)},
      ∀ r : β, IsClosed (f ⁻¹' Iic (r : WithTop β))
    ] := by
  refine List.tfae_of_forall (b := LowerSemicontinuous f) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (lowerSemicontinuous_iff_isClosed_coe_epigraph f).symm
  · exact (lowerSemicontinuous_iff_isClosed_coe_sublevel_sets f).symm

end WithTop

/-- Adding a continuous real-valued perturbation to a lower-semicontinuous
`WithTop ℝ`-valued function preserves lower semicontinuity. -/
public theorem LowerSemicontinuous.withTop_add_continuous_real
    {P : Type*} [TopologicalSpace P] {f : P → WithTop ℝ} {g : P → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun p ↦ f p + (g p : WithTop ℝ)) := by
  refine (WithTop.lowerSemicontinuous_iff_isClosed_coe_sublevel_sets _).2 fun r ↦ ?_
  -- A finite sublevel is the pullback of the epigraph at the shifted level.
  have hcont : Continuous (fun p : P ↦ (p, r - g p)) :=
    continuous_id.prodMk (continuous_const.sub hg)
  have hsublevel : (fun p ↦ f p + (g p : WithTop ℝ)) ⁻¹' Set.Iic (r : WithTop ℝ) =
      (fun p ↦ (p, r - g p)) ⁻¹' {q : P × ℝ | f q.1 ≤ (q.2 : WithTop ℝ)} := by
    ext p
    change f p + (g p : WithTop ℝ) ≤ (r : WithTop ℝ) ↔
      f p ≤ ((r - g p : ℝ) : WithTop ℝ)
    by_cases hp : f p = ⊤
    · simp only [hp, WithTop.top_add, top_le_iff, WithTop.coe_ne_top]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hp
    rw [← hs, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact le_sub_iff_add_le.symm
  rw [hsublevel]
  exact ((WithTop.lowerSemicontinuous_iff_isClosed_coe_epigraph f).1 hf).preimage hcont

open Filter

/-- A strict lower bound for a `WithTop ℝ` sum
lies below the sum of two real strict lower bounds for the summands. -/
private lemma existsRealBoundsForSum {left right : WithTop ℝ} {threshold : ℝ}
    (h : (threshold : WithTop ℝ) < left + right) :
    ∃ a b : ℝ, (a : WithTop ℝ) < left ∧ (b : WithTop ℝ) < right ∧ threshold < a + b := by
  -- At a top value the corresponding real lower bound is unrestricted.
  cases left with
  | top =>
    cases right with
    | top =>
      refine ⟨threshold + 1, 0, WithTop.coe_lt_top _, WithTop.coe_lt_top _, ?_⟩
      linarith
    | coe right =>
      refine ⟨threshold - right + 2, right - 1, WithTop.coe_lt_top _, ?_, ?_⟩
      · rw [WithTop.coe_lt_coe]
        linarith
      · linarith
  | coe left =>
    cases right with
    | top =>
      refine ⟨left - 1, threshold - left + 2, ?_, WithTop.coe_lt_top _, ?_⟩
      · rw [WithTop.coe_lt_coe]
        linarith
      · linarith
    | coe right =>
      -- At two finite values spend a quarter of the slack at each summand.
      rw [← WithTop.coe_add, WithTop.coe_lt_coe] at h
      refine ⟨left - (left + right - threshold) / 4, right - (left + right - threshold) / 4,
        ?_, ?_, ?_⟩
      · rw [WithTop.coe_lt_coe]
        linarith
      · rw [WithTop.coe_lt_coe]
        linarith
      · linarith

/-- Addition preserves lower semicontinuity for
functions valued in `WithTop ℝ`. -/
public theorem LowerSemicontinuous.withTop_add {X : Type*} [TopologicalSpace X]
    {f g : X → WithTop ℝ} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x threshold hthreshold
  -- The two eventual lower bounds yield the desired eventual bound for the sum.
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp hthreshold.ne_top
  obtain ⟨a, b, ha, hb, hab⟩ := existsRealBoundsForSum hthreshold
  filter_upwards [hf x _ ha, hg x _ hb] with y hyf hyg
  have hcast : (c : WithTop ℝ) < (a : WithTop ℝ) + b := by
    rwa [← WithTop.coe_add, WithTop.coe_lt_coe]
  exact hcast.trans_le (add_le_add hyf.le hyg.le)

/-- The extended-real indicator of a closed set is lower semicontinuous. -/
public lemma IsClosed.lowerSemicontinuous_indicatorTop {E : Type*} [TopologicalSpace E]
    {B : Set E} (hB : IsClosed B) : LowerSemicontinuous B.indicatorTop := by
  -- Strict superlevel sets of the indicator are empty, the complement of `B`, or the whole space.
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr (fun a ↦ ?_)
  rcases eq_or_lt_of_le (le_top (a := a)) with rfl | ha
  · simpa only [Set.Ioi_top, Set.preimage_empty] using isOpen_empty (X := E)
  by_cases h : a < 0
  · have hEq : B.indicatorTop ⁻¹' Set.Ioi a = Set.univ := by
      ext y
      by_cases hy : y ∈ B
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicatorTop_of_mem _ _ hy, h, Set.mem_univ]
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicatorTop_of_notMem _ _ hy,
          ha, Set.mem_univ]
    rw [hEq]
    exact isOpen_univ
  · have hEq : B.indicatorTop ⁻¹' Set.Ioi a = Bᶜ := by
      ext y
      by_cases hy : y ∈ B
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicatorTop_of_mem _ _ hy,
          Set.mem_compl_iff, h, hy, not_true_eq_false]
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicatorTop_of_notMem _ _ hy,
          Set.mem_compl_iff, ha, hy, not_false_eq_true]
    rw [hEq]
    exact hB.isOpen_compl

/-- Lower semicontinuity is unchanged by including `WithTop ℝ`
in `EReal`. -/
public lemma WithTop.lowerSemicontinuous_withBotSome_iff {E : Type*} [TopologicalSpace E]
    {F : E → WithTop ℝ} : LowerSemicontinuous (WithBot.some ∘ F : E → EReal) ↔
      LowerSemicontinuous F := by
  -- A lifted strict level test is either a level test of `F` or the trivial test above `⊥`.
  constructor
  · intro h x a ha
    exact (h x (WithBot.some a) (WithBot.coe_lt_coe.mpr ha)).mono
      (fun _ hy ↦ WithBot.coe_lt_coe.mp hy)
  · intro h x a ha
    induction a using WithBot.recBotCoe with
    | bot => exact Filter.Eventually.of_forall (fun _ ↦ WithBot.bot_lt_coe _)
    | coe a =>
      exact (h x a (WithBot.coe_lt_coe.mp ha)).mono (fun _ hy ↦ WithBot.coe_lt_coe.mpr hy)
