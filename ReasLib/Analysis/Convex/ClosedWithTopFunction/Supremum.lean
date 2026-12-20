/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import ReasLib.Order.ConditionallyCompleteLattice.Pointwise

/-!
# Pointwise suprema of closed convex functions

The real-height epigraph of a nonempty pointwise supremum is the
intersection of the epigraphs of its slices. This proves preservation
of closed convexity both on a common constraint set restricted to
finite supremum values and with each slice on its own effective domain.
The module also treats suprema over nonnegative weight vectors of
finite weighted sums and defines the active indices that attain a
supremum at a given point.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 3.
-/

@[expose] public section

noncomputable section

universe u v

open scoped BigOperators WithTopConvexAnalysis

variable {ι : Type u} {X : Type v}

/-- The finite-value domain of the pointwise supremum over `Δ` inside `Q`, given by intersecting `Q` with
the effective domain of the supremum. -/
abbrev pointwiseSupremumOnEffectiveDomain
    (Q : Set X) (Δ : Set ι) (φ : X → ι → WithTop ℝ) : Set X :=
  Q ∩ dom (pointwiseSupremumOn Δ φ)

/-- Membership in `pointwiseSupremumOnEffectiveDomain Q Δ φ` means lying in `Q` and in the
canonical effective domain of `pointwiseSupremumOn Δ φ`. -/
@[simp]
theorem mem_pointwiseSupremumOnEffectiveDomain_iff
    {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} :
    x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ ↔
      x ∈ Q ∧ x ∈ dom (pointwiseSupremumOn Δ φ) :=
  Iff.rfl

/-- Membership in `pointwiseSupremumOnEffectiveDomain Q Δ φ` can be read as a finiteness
condition on the pointwise supremum. -/
theorem mem_pointwiseSupremumOnEffectiveDomain_iff_lt_top
    {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} :
    x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ ↔
      x ∈ Q ∧ pointwiseSupremumOn Δ φ x < ⊤ := by
  rw [mem_pointwiseSupremumOnEffectiveDomain_iff, mem_withTopEffectiveDomain_iff]

/-- The active index set at `x` consists of the parameters in `Δ` whose slice value at `x`
attains the pointwise supremum over `Δ`. -/
def pointwiseSupremumOnActiveIndices
    (Δ : Set ι) (φ : X → ι → WithTop ℝ) (x : X) : Set ι :=
  {y | y ∈ Δ ∧ φ x y = pointwiseSupremumOn Δ φ x}

/-- An index is active at `x` exactly when it belongs to `Δ` and its slice value at `x`
equals the pointwise supremum. -/
@[simp]
theorem mem_pointwiseSupremumOnActiveIndices_iff
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι} :
    y ∈ pointwiseSupremumOnActiveIndices Δ φ x ↔
      y ∈ Δ ∧ φ x y = pointwiseSupremumOn Δ φ x :=
  Iff.rfl

namespace ClosedConvexOn

/-- Every admissible slice value lies below the pointwise supremum. -/
lemma slice_le_pointwiseSupremumOn
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι}
    (hy : y ∈ Δ) :
    φ x y ≤ pointwiseSupremumOn Δ φ x := by
  -- The chosen slice contributes one element to the supremum-defining image set.
  rw [pointwiseSupremumOn_apply]
  refine le_csSup ?_ ?_
  · exact ⟨⊤, fun _ _ ↦ le_top⟩
  · exact ⟨y, hy, rfl⟩

/-- For a nonempty index set `Δ`, a uniform real upper bound on the admissible slices at `x`
also bounds their pointwise supremum at `x`. -/
lemma pointwiseSupremumOn_le_of_forall_le
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {t : ℝ}
    (hΔ : Δ.Nonempty)
    (hupper : ∀ y ∈ Δ, φ x y ≤ t) :
    pointwiseSupremumOn Δ φ x ≤ t := by
  -- The supremum is below `t` because every element of its defining image set is below `t`.
  rw [pointwiseSupremumOn_apply]
  refine csSup_le ?_ ?_
  · rcases hΔ with ⟨y, hy⟩
    exact ⟨φ x y, ⟨y, hy, rfl⟩⟩
  · intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    exact hupper y hy

end ClosedConvexOn

namespace WithTopConvexAnalysis

/-- The effective epigraph of the pointwise supremum over a nonempty set is the intersection of
the effective epigraphs of its slices, each taken over its own effective domain. -/
theorem effectiveEpigraph_pointwiseSupremumOn_eq_iInter
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} (hΔ : Δ.Nonempty) :
    effectiveEpigraph (pointwiseSupremumOn Δ φ) =
      ⋂ y : Δ, effectiveEpigraph (fun x ↦ φ x y) := by
  ext p
  rw [Set.mem_iInter]
  constructor
  · intro hp y
    have hle : φ p.1 y ≤ (p.2 : WithTop ℝ) :=
      (ClosedConvexOn.slice_le_pointwiseSupremumOn (φ := φ) (x := p.1) y.2).trans
        (mem_effectiveEpigraph_iff.mp hp).2
    -- A real upper bound forces the slice value to be finite.
    exact mem_effectiveEpigraph_iff.mpr ⟨lt_of_le_of_lt hle (WithTop.coe_lt_top _), hle⟩
  · intro hp
    have hle : pointwiseSupremumOn Δ φ p.1 ≤ (p.2 : WithTop ℝ) :=
      ClosedConvexOn.pointwiseSupremumOn_le_of_forall_le (φ := φ) (x := p.1) hΔ fun y hy ↦
        (mem_effectiveEpigraph_iff.mp (hp ⟨y, hy⟩)).2
    exact mem_effectiveEpigraph_iff.mpr ⟨lt_of_le_of_lt hle (WithTop.coe_lt_top _), hle⟩

end WithTopConvexAnalysis

/-- For a nonempty index set `Δ`, the constrained epigraph of the pointwise supremum on its
finite-value domain inside `Q` is the intersection of the constrained epigraphs of the slices
on `Q`. -/
lemma constrainedEpigraph_pointwiseSupremumOn_eq_iInter
    {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ}
    (hΔ : Δ.Nonempty) :
    constrainedEpigraph (pointwiseSupremumOnEffectiveDomain Q Δ φ) (pointwiseSupremumOn Δ φ) =
      ⋂ y : Δ, constrainedEpigraph Q (fun x ↦ φ x y) := by
  ext p
  constructor
  · intro hp
    rw [Set.mem_iInter]
    intro y
    rcases mem_constrainedEpigraph_iff.mp hp with ⟨hpEff, hpLe⟩
    rcases mem_pointwiseSupremumOnEffectiveDomain_iff.mp hpEff with ⟨hpQ, _⟩
    -- Every slice sits below the supremum, so the epigraph point belongs to each slice epigraph.
    refine mem_constrainedEpigraph_iff.mpr ?_
    exact ⟨hpQ, le_trans (ClosedConvexOn.slice_le_pointwiseSupremumOn y.2) hpLe⟩
  · intro hp
    rw [Set.mem_iInter] at hp
    rcases hΔ with ⟨y0, hy0⟩
    have hp0 : p ∈ constrainedEpigraph Q (fun x ↦ φ x y0) := hp ⟨y0, hy0⟩
    rcases mem_constrainedEpigraph_iff.mp hp0 with ⟨hpQ, _⟩
    have hslice_upper : ∀ y ∈ Δ, φ p.1 y ≤ p.2 := by
      intro y hy
      exact (mem_constrainedEpigraph_iff.mp (hp ⟨y, hy⟩)).2
    have hsup_le :
        pointwiseSupremumOn Δ φ p.1 ≤ p.2 :=
      ClosedConvexOn.pointwiseSupremumOn_le_of_forall_le ⟨y0, hy0⟩ hslice_upper
    have hp2_lt_top : ((p.2 : ℝ) : WithTop ℝ) < ⊤ :=
      WithTop.coe_lt_top p.2
    have hsup_lt_top : pointwiseSupremumOn Δ φ p.1 < ⊤ :=
      lt_of_le_of_lt hsup_le hp2_lt_top
    have hpEff : p.1 ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ :=
      (mem_pointwiseSupremumOnEffectiveDomain_iff_lt_top).2 ⟨hpQ, hsup_lt_top⟩
    -- The uniform slice bound upgrades to a bound on the supremum, and the real height enforces
    -- finiteness of that supremum on the base point.
    exact mem_constrainedEpigraph_iff.mpr ⟨hpEff, hsup_le⟩

namespace ClosedConvexOn

variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- If `Δ` is nonempty and each slice `x ↦ φ x y` with `y ∈ Δ` is closed and convex on `Q`,
then their pointwise supremum is closed and convex on the finite-value domain
`{x ∈ Q | sup_{y ∈ Δ} φ x y < +∞}`. -/
-- Proof sketch: the constrained epigraph of `pointwiseSupremumOn Δ φ` over
-- `pointwiseSupremumOnEffectiveDomain Q Δ φ` is the intersection over `y ∈ Δ` of the constrained
-- epigraphs of the slices `x ↦ φ x y`. Intersections preserve closedness and convexity, and the
-- finiteness-on-domain clause is built into `pointwiseSupremumOnEffectiveDomain`.
theorem pointwise_sSup
    {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ}
    (hΔ : Δ.Nonempty)
    (hφ : ∀ y ∈ Δ, ClosedConvexOn Q (fun x ↦ φ x y)) :
    ClosedConvexOn (pointwiseSupremumOnEffectiveDomain Q Δ φ) (pointwiseSupremumOn Δ φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    -- The effective-domain component of the target is already packaged in the definition.
    exact (mem_pointwiseSupremumOnEffectiveDomain_iff.mp hx).2
  · -- Rewrite the constrained epigraph as a slice intersection and use closedness of each slice.
    rw [constrainedEpigraph_pointwiseSupremumOn_eq_iInter
      (Q := Q) (Δ := Δ) (φ := φ) hΔ]
    refine isClosed_iInter ?_
    intro y
    exact (hφ y y.2).isClosed_constrainedEpigraph
  · -- The same intersection identity preserves convexity as well.
    rw [constrainedEpigraph_pointwiseSupremumOn_eq_iInter
      (Q := Q) (Δ := Δ) (φ := φ) hΔ]
    refine convex_iInter ?_
    intro y
    exact (hφ y y.2).convex_constrainedEpigraph

end ClosedConvexOn

namespace ClosedConvexFunction

variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- The pointwise supremum of a nonempty family of closed convex functions is closed and convex,
with each slice considered on its own effective domain. -/
theorem pointwise_sSup
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} (hΔ : Δ.Nonempty)
    (hφ : ∀ y ∈ Δ, ClosedConvexFunction (fun x ↦ φ x y)) :
    ClosedConvexFunction (pointwiseSupremumOn Δ φ) := by
  have hepi := WithTopConvexAnalysis.effectiveEpigraph_pointwiseSupremumOn_eq_iInter
    (φ := φ) hΔ
  refine ⟨subset_rfl, ?_, ?_⟩
  · change IsClosed (WithTopConvexAnalysis.effectiveEpigraph (pointwiseSupremumOn Δ φ))
    rw [hepi]
    exact isClosed_iInter fun y ↦ (hφ y y.2).isClosed_constrainedEpigraph
  · change Convex ℝ (WithTopConvexAnalysis.effectiveEpigraph (pointwiseSupremumOn Δ φ))
    rw [hepi]
    exact convex_iInter fun y ↦ (hφ y y.2).convex_constrainedEpigraph

end ClosedConvexFunction

section

variable {Y : Type u} {j : Type v} [Fintype j]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- For a nonempty set of coordinatewise nonnegative weight vectors, the pointwise supremum of
the finite weighted sums of closed convex `WithTop ℝ`-valued functions is closed and convex. -/
theorem ClosedConvexFunction.pointwise_sSup_nonneg_weighted
    {Δ : Set (j → ℝ)} {f : j → Y → WithTop ℝ}
    (hΔ_nonempty : Δ.Nonempty)
    (hΔ_nonneg : ∀ ⦃weights⦄, weights ∈ Δ → ∀ i, 0 ≤ weights i)
    (hf : ∀ i, ClosedConvexFunction (f i)) :
    ClosedConvexFunction
      (pointwiseSupremumOn Δ (fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x)) := by
  -- Each weighted slice is closed and convex by finite summation.
  apply ClosedConvexFunction.pointwise_sSup hΔ_nonempty
  intro weights hw
  exact ClosedConvexFunction.finset_nonneg_weighted_sum Finset.univ
    (fun i _ ↦ hΔ_nonneg hw i) (fun i _ ↦ hf i)

end

end
