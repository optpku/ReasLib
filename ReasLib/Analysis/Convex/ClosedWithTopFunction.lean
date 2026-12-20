/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import ReasLib.Analysis.Convex.WithTopFunction.WeightedAdd
import Mathlib.Tactic.Continuity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closed convex functions with values in WithTop ℝ

Closed convexity on a constraint set requires the function to be
finite there and its real-height epigraph over that set to be closed
and convex. This gives lower semicontinuity relative to the constraint
set. The module proves preservation under closed convex restrictions,
nonnegative scaling, sums, and pairwise maxima. It also treats finite
weighted sums and the weighted addition restricted to the common
effective domain.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 3.
-/

@[expose] public section

universe u

open scoped WithTopConvexAnalysis

section

variable {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- An `ℝ ∪ {+∞}`-valued function on a real module equipped with a topology is closed and
convex on `Q` when `Q ⊆ dom f` and its constrained epigraph is a closed convex subset of
`X × ℝ`. -/
def ClosedConvexOn (Q : Set X) (f : X → WithTop ℝ) : Prop :=
  Q ⊆ dom f ∧
    IsClosed (constrainedEpigraph Q f) ∧
    Convex ℝ (constrainedEpigraph Q f)

namespace ClosedConvexOn

variable {Q : Set X} {f : X → WithTop ℝ}

/-- A function that is closed and convex on `Q` is finite on every point of `Q`. -/
-- Proof sketch: unfold `ClosedConvexOn` and read off the first conjunct recording
-- `Q ⊆ dom f`.
theorem subset_withTopEffectiveDomain (hf : ClosedConvexOn Q f) :
    Q ⊆ dom f :=
  hf.1

/-- A function that is closed and convex on `Q` has a closed constrained epigraph over `Q`. -/
-- Proof sketch: unfold `ClosedConvexOn` and project to the second conjunct.
theorem isClosed_constrainedEpigraph (hf : ClosedConvexOn Q f) :
    IsClosed (constrainedEpigraph Q f) :=
  hf.2.1

/-- A function that is closed and convex on `Q` has a convex constrained epigraph over `Q`. -/
-- Proof sketch: unfold `ClosedConvexOn` and project to the final conjunct.
theorem convex_constrainedEpigraph (hf : ClosedConvexOn Q f) :
    Convex ℝ (constrainedEpigraph Q f) :=
  hf.2.2

/-- The finite real part of a function that is closed and convex on `Q` is convex on `Q`. -/
theorem convexOn_withTopRealPart (hf : ClosedConvexOn Q f) :
    ConvexOn ℝ Q (withTopRealPart f) := by
  refine (convexOn_iff_convex_epigraph).2 ?_
  simpa only [constrainedEpigraph_eq_epigraph_withTopRealPart hf.subset_withTopEffectiveDomain] using
    hf.convex_constrainedEpigraph

/-- A function that is closed and convex on `Q` has a convex feasible set `Q`. -/
theorem convex (hf : ClosedConvexOn Q f) :
    Convex ℝ Q :=
  hf.convexOn_withTopRealPart.1

/-- Restricting a closed convex function to a closed convex subset preserves closed convexity. -/
theorem restrict
    {Q Q₁ : Set X} (hf : ClosedConvexOn Q f) (hQ₁_closed : IsClosed Q₁)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₁Q : Q₁ ⊆ Q) :
    ClosedConvexOn Q₁ f := by
  have hQ₁_domain : Q₁ ⊆ dom f := fun x hx ↦
    hf.subset_withTopEffectiveDomain (hQ₁Q hx)
  have hEpigraph :
      constrainedEpigraph Q₁ f = (Q₁ ×ˢ (Set.univ : Set ℝ)) ∩ constrainedEpigraph Q f :=
    constrainedEpigraph_eq_prod_univ_inter_of_subset hQ₁Q
  refine ⟨hQ₁_domain, ?_, ?_⟩
  · rw [hEpigraph]
    exact (hQ₁_closed.prod isClosed_univ).inter hf.isClosed_constrainedEpigraph
  · rw [hEpigraph]
    exact (hQ₁_convex.prod convex_univ).inter hf.convex_constrainedEpigraph

/-- The finite real part of a function that is closed and convex on `Q` is lower
semicontinuous on `Q`. -/
theorem lowerSemicontinuousOn_withTopRealPart
    {Q : Set X} {f : X → WithTop ℝ} (hf : ClosedConvexOn Q f) :
    LowerSemicontinuousOn (withTopRealPart f) Q := by
  -- Restrict to the subtype `Q`, where the owner epigraph becomes an ordinary epigraph.
  rw [← lowerSemicontinuous_restrict_iff]
  refine (lowerSemicontinuous_iff_isClosed_epigraph).2 ?_
  let embedding : Q × ℝ → X × ℝ := fun p ↦ ((p.1 : X), p.2)
  have hEmbedding : Continuous embedding := by
    continuity
  -- Compare the subtype epigraph directly with the pulled-back constrained epigraph.
  convert hf.isClosed_constrainedEpigraph.preimage hEmbedding using 1
  ext p
  constructor
  · intro hp
    exact ⟨p.1.2, (withTopRealPart_le_iff (hf.subset_withTopEffectiveDomain p.1.2)).1 hp⟩
  · intro hp
    exact (withTopRealPart_le_iff (hf.subset_withTopEffectiveDomain p.1.2)).2 hp.2

/-- For two closed convex functions, taking the finite real part commutes with addition
at every point in the intersection of their feasible sets. -/
theorem withTopRealPart_add_of_mem_inter
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ} {x : X}
    (hf₁ : ClosedConvexOn Q₁ f₁) (hf₂ : ClosedConvexOn Q₂ f₂) (hx : x ∈ Q₁ ∩ Q₂) :
    withTopRealPart (f₁ + f₂) x = withTopRealPart f₁ x + withTopRealPart f₂ x := by
  have hx₁ : x ∈ dom f₁ := hf₁.subset_withTopEffectiveDomain hx.1
  have hx₂ : x ∈ dom f₂ := hf₂.subset_withTopEffectiveDomain hx.2
  -- On the common feasible set, both summands are finite, so the pointwise `WithTop` sum is the
  -- ordinary real sum.
  rw [withTopRealPart]
  simpa [Function.comp, Pi.add_apply] using
    (WithTop.untop₀_add (ne_of_lt hx₁) (ne_of_lt hx₂))

/-- The `EReal` extension of a function that is closed and convex on its feasible set is
lower semicontinuous on the whole space. -/
theorem constrainedERealExtension_lowerSemicontinuous
    {Q : Set X} {f : X → WithTop ℝ} (hf : ClosedConvexOn Q f) :
    LowerSemicontinuous (constrainedERealExtension Q f) := by
  -- Read lower semicontinuity through closed sublevel preimages and handle the three `EReal`
  -- height regimes separately: `⊥`, a finite real level, and `⊤`.
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hyTop
  · simp
  rcases eq_or_ne y ⊥ with rfl | hyBot
  · have hEmpty : constrainedERealExtension Q f ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
      ext x
      simp [Set.preimage, constrainedERealExtension_ne_bot]
    rw [hEmpty]
    exact isClosed_empty
  · lift y to ℝ using ⟨hyTop, hyBot⟩
    -- Finite real slices are exactly pullbacks of the original constrained epigraph.
    have hCont : Continuous (fun x : X ↦ (x, y)) := by
      continuity
    change IsClosed {x | constrainedERealExtension Q f x ≤ (y : EReal)}
    rw [constrainedERealExtension_preimage_Iic_real (Q := Q) (f := f) (r := y)]
    exact hf.isClosed_constrainedEpigraph.preimage hCont

/-- On the common feasible set, the sum of the two `EReal` extensions agrees with the
`EReal` image of the original pointwise sum. -/
private theorem constrainedERealExtension_sum_eq_of_mem_inter
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ} (hf₁ : ClosedConvexOn Q₁ f₁)
    (hf₂ : ClosedConvexOn Q₂ f₂) {x : X} (hx : x ∈ Q₁ ∩ Q₂) :
    constrainedERealExtension Q₁ f₁ x + constrainedERealExtension Q₂ f₂ x =
      withTopToEReal ((f₁ + f₂) x) := by
  have hx₁ : x ∈ dom f₁ := hf₁.subset_withTopEffectiveDomain hx.1
  have hx₂ : x ∈ dom f₂ := hf₂.subset_withTopEffectiveDomain hx.2
  have hxAdd : x ∈ dom (f₁ + f₂) := by
    -- The common feasible set keeps both summands finite, hence also their pointwise sum.
    rw [mem_withTopEffectiveDomain_iff, Pi.add_apply]
    simpa [WithTop.add_lt_top] using And.intro hx₁ hx₂
  -- Rewrite both extensions to their finite real parts and use the already-proved real-part sum
  -- identity on the intersection.
  calc
    constrainedERealExtension Q₁ f₁ x + constrainedERealExtension Q₂ f₂ x
        = ((withTopRealPart f₁ x : ℝ) : EReal) + ((withTopRealPart f₂ x : ℝ) : EReal) := by
            have h₁ :
                constrainedERealExtension Q₁ f₁ x = ((withTopRealPart f₁ x : ℝ) : EReal) := by
              rw [constrainedERealExtension, ite_eq_left hx.1]
              exact (coe_withTopRealPart_toEReal (f := f₁) hx₁).symm
            have h₂ :
                constrainedERealExtension Q₂ f₂ x = ((withTopRealPart f₂ x : ℝ) : EReal) := by
              rw [constrainedERealExtension, ite_eq_left hx.2]
              exact (coe_withTopRealPart_toEReal (f := f₂) hx₂).symm
            rw [h₁, h₂]
    _ = (((withTopRealPart f₁ x + withTopRealPart f₂ x : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_add]
    _ = ((withTopRealPart (f₁ + f₂) x : ℝ) : EReal) := by
      rw [← withTopRealPart_add_of_mem_inter (hf₁ := hf₁) (hf₂ := hf₂) (x := x) hx]
    _ = withTopToEReal ((f₁ + f₂) x) := by
      exact coe_withTopRealPart_toEReal (f := f₁ + f₂) hxAdd

/-- The sum of two closed convex functions has an ambient closed constrained epigraph
over the intersection of their feasible sets. -/
private theorem isClosed_constrainedEpigraph_add_inter
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ} (hf₁ : ClosedConvexOn Q₁ f₁)
    (hf₂ : ClosedConvexOn Q₂ f₂) :
    IsClosed (constrainedEpigraph (Q₁ ∩ Q₂) (f₁ + f₂)) := by
  let g₁ := constrainedERealExtension Q₁ f₁
  let g₂ := constrainedERealExtension Q₂ f₂
  have hAddDom : (Q₁ ∩ Q₂) ⊆ dom (f₁ + f₂) := by
    intro x hx
    have hx₁ : x ∈ dom f₁ := hf₁.subset_withTopEffectiveDomain hx.1
    have hx₂ : x ∈ dom f₂ := hf₂.subset_withTopEffectiveDomain hx.2
    -- Feasible points for both summands keep the pointwise sum finite.
    rw [mem_withTopEffectiveDomain_iff, Pi.add_apply]
    simpa [WithTop.add_lt_top] using And.intro hx₁ hx₂
  have hLsc₁ : LowerSemicontinuous g₁ :=
    constrainedERealExtension_lowerSemicontinuous (Q := Q₁) (f := f₁) hf₁
  have hLsc₂ : LowerSemicontinuous g₂ :=
    constrainedERealExtension_lowerSemicontinuous (Q := Q₂) (f := f₂) hf₂
  have hSumLsc : LowerSemicontinuous (fun x ↦ g₁ x + g₂ x) := by
    -- The sum is lower semicontinuous because both extensions avoid `⊥`, exactly the side
    -- condition needed for continuity of `EReal` addition at each point.
    refine hLsc₁.add' hLsc₂ ?_
    intro x
    refine EReal.continuousAt_add (p := (g₁ x, g₂ x)) ?_ ?_
    · right
      simpa [g₂] using
        (constrainedERealExtension_ne_bot (Q := Q₂) (f := f₂) (x := x))
    · left
      simpa [g₁] using
        (constrainedERealExtension_ne_bot (Q := Q₁) (f := f₁) (x := x))
  have hClosedLift : IsClosed {p : X × ℝ | g₁ p.1 + g₂ p.1 ≤ (p.2 : EReal)} := by
    -- Pull the closed `EReal` epigraph back along the continuous real-to-`EReal` height map.
    have hCont : Continuous (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) := by
      exact Continuous.prodMk continuous_fst (continuous_coe_real_ereal.comp continuous_snd)
    simpa using
      (hSumLsc.isClosed_epigraph.preimage hCont)
  -- Identify the pulled-back global epigraph with the constrained epigraph of the sum.
  convert hClosedLift using 1
  rw [constrainedEpigraph_eq_epigraph_withTopRealPart hAddDom]
  ext p
  by_cases hp₁ : p.1 ∈ Q₁
  · by_cases hp₂ : p.1 ∈ Q₂
    · have hsum :
          g₁ p.1 + g₂ p.1 = withTopToEReal ((f₁ + f₂) p.1) := by
        simpa [g₁, g₂] using
          constrainedERealExtension_sum_eq_of_mem_inter
            (hf₁ := hf₁) (hf₂ := hf₂) (x := p.1) ⟨hp₁, hp₂⟩
      have hpAdd : p.1 ∈ dom (f₁ + f₂) := hAddDom ⟨hp₁, hp₂⟩
      have hreal :
          g₁ p.1 + g₂ p.1 = ((withTopRealPart (f₁ + f₂) p.1 : ℝ) : EReal) := by
        rw [hsum]
        exact (coe_withTopRealPart_toEReal (f := f₁ + f₂) hpAdd).symm
      -- On the common feasible set, the lifted sum is exactly the original sum.
      simp [hp₁, hp₂, hreal]
    · have hg₁_neBot : g₁ p.1 ≠ ⊥ := by
        simpa [g₁] using
          (constrainedERealExtension_ne_bot (Q := Q₁) (f := f₁) (x := p.1))
      have hg₂_top : g₂ p.1 = ⊤ := by
        unfold g₂ constrainedERealExtension
        simp [hp₂]
      have htop : g₁ p.1 + g₂ p.1 = ⊤ := by
        rw [hg₂_top]
        exact EReal.add_top_of_ne_bot hg₁_neBot
      -- If `p.1 ∉ Q₂`, the second extension is `⊤`, so the lifted inequality to a real height
      -- is impossible.
      simp [hp₁, hp₂, htop]
  · by_cases hp₂ : p.1 ∈ Q₂
    · have hg₂_neBot : g₂ p.1 ≠ ⊥ := by
        simpa [g₂] using
          (constrainedERealExtension_ne_bot (Q := Q₂) (f := f₂) (x := p.1))
      have hg₁_top : g₁ p.1 = ⊤ := by
        unfold g₁ constrainedERealExtension
        simp [hp₁]
      have htop : g₁ p.1 + g₂ p.1 = ⊤ := by
        rw [hg₁_top]
        exact EReal.top_add_of_ne_bot hg₂_neBot
      -- Symmetrically, if `p.1 ∉ Q₁`, the first extension is `⊤`, so the inequality is
      -- impossible at a real height.
      simp [hp₁, hp₂, htop]
    · -- Outside both feasible sets, both extensions are `⊤`.
      have htop : g₁ p.1 + g₂ p.1 = ⊤ := by
        unfold g₁ g₂ constrainedERealExtension
        simp [hp₁, hp₂]
      simp [hp₁, hp₂, htop]

/-- Scaling a closed convex function by a nonnegative real scalar preserves convexity
and lower semicontinuity of its finite real part on the original feasible set. -/
theorem nonneg_smul_convexOn_lowerSemicontinuousOn
    {Q : Set X} {f : X → WithTop ℝ} {β : ℝ}
    (hf : ClosedConvexOn Q f) (hβ : 0 ≤ β) :
    ConvexOn ℝ Q (withTopRealPart (((β : WithTop ℝ) • f))) ∧
      LowerSemicontinuousOn (withTopRealPart (((β : WithTop ℝ) • f))) Q := by
  have hConvBase : ConvexOn ℝ Q (fun x ↦ β * withTopRealPart f x) :=
    hf.convexOn_withTopRealPart.smul hβ
  have hLscBase : LowerSemicontinuousOn (fun x ↦ β * withTopRealPart f x) Q :=
    Continuous.comp_lowerSemicontinuousOn (continuous_const_mul β)
      hf.lowerSemicontinuousOn_withTopRealPart (monotone_mul_left_of_nonneg hβ)
  refine ⟨?_, ?_⟩
  · -- Rewrite the scaled finite part to the standard `ConvexOn.smul` surface.
    refine hConvBase.congr ?_
    intro x hx
    exact (withTopRealPart_smul_of_mem_feasible (β := β) (x := x) (f := f)).symm
  · -- The lower-semicontinuity proof uses the same normalization, now pointwise within `Q`.
    intro x hx
    refine (hLscBase x hx).congr_of_eventuallyEq hx ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      simpa [eq_comm] using
        (withTopRealPart_smul_of_mem_feasible (β := β) (x := y) (f := f))

/-- Scaling a closed convex function by a nonnegative real scalar preserves closed
convexity on a closed feasible set. -/
theorem nonneg_smul
    {Q : Set X} {f : X → WithTop ℝ} {β : ℝ}
    (hf : ClosedConvexOn Q f) (hβ : 0 ≤ β) (hQ : IsClosed Q) :
    ClosedConvexOn Q ((β : WithTop ℝ) • f) := by
  have hScaled :
      ConvexOn ℝ Q (withTopRealPart (((β : WithTop ℝ) • f))) ∧
        LowerSemicontinuousOn (withTopRealPart (((β : WithTop ℝ) • f))) Q :=
    nonneg_smul_convexOn_lowerSemicontinuousOn (hf := hf) hβ
  have hScaledDom : Q ⊆ dom ((β : WithTop ℝ) • f) := by
    intro x hx
    have hxDom : x ∈ dom f := hf.subset_withTopEffectiveDomain hx
    -- On feasible points, the scaled value is a finite real number inside `WithTop ℝ`.
    rw [mem_withTopEffectiveDomain_iff, Pi.smul_apply, smul_eq_mul,
      ← coe_withTopRealPart (f := f) hxDom, ← WithTop.coe_mul]
    simpa [WithTop.coe_mul] using
      (show (((β * (f x).untop₀ : ℝ) : WithTop ℝ)) < ⊤ from WithTop.coe_lt_top _)
  refine ⟨hScaledDom, ?_, ?_⟩
  · -- The extra closedness of `Q` upgrades the lower-semicontinuity result back to owner
    -- closedness of the constrained epigraph.
    simpa [constrainedEpigraph_eq_epigraph_withTopRealPart hScaledDom] using
      (lowerSemicontinuousOn_iff_isClosed_epigraph hQ).1 hScaled.2
  · -- The convexity of the scaled finite part gives convexity of its epigraph.
    simpa [constrainedEpigraph_eq_epigraph_withTopRealPart hScaledDom] using
      (convexOn_iff_convex_epigraph).1 hScaled.1

/-- The pointwise sum of two closed convex functions is closed and convex on the
intersection of their feasible sets. -/
theorem add_inter
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ}
    (hf₁ : ClosedConvexOn Q₁ f₁) (hf₂ : ClosedConvexOn Q₂ f₂) :
    ClosedConvexOn (Q₁ ∩ Q₂) (f₁ + f₂) := by
  have hAddDom : (Q₁ ∩ Q₂) ⊆ dom (f₁ + f₂) := by
    intro x hx
    have hx₁ : x ∈ dom f₁ := hf₁.subset_withTopEffectiveDomain hx.1
    have hx₂ : x ∈ dom f₂ := hf₂.subset_withTopEffectiveDomain hx.2
    -- On the common feasible set, both summands are finite, so the pointwise sum is finite.
    rw [mem_withTopEffectiveDomain_iff, Pi.add_apply]
    simpa [WithTop.add_lt_top] using And.intro hx₁ hx₂
  have hConv₁ : ConvexOn ℝ (Q₁ ∩ Q₂) (withTopRealPart f₁) := by
    refine ⟨hf₁.convex.inter hf₂.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hf₁.convexOn_withTopRealPart.2 hx.1 hy.1 ha hb hab
  have hConv₂ : ConvexOn ℝ (Q₁ ∩ Q₂) (withTopRealPart f₂) := by
    refine ⟨hf₁.convex.inter hf₂.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hf₂.convexOn_withTopRealPart.2 hx.2 hy.2 ha hb hab
  have hConvAdd :
      ConvexOn ℝ (Q₁ ∩ Q₂) (withTopRealPart (f₁ + f₂)) := by
    -- On the common feasible set, the owner sum reduces to the ordinary real sum.
    refine (hConv₁.add hConv₂).congr ?_
    intro x hx
    simpa [eq_comm] using
      (withTopRealPart_add_of_mem_inter (hf₁ := hf₁) (hf₂ := hf₂) (x := x) hx)
  have hConvEpigraph :
      Convex ℝ (constrainedEpigraph (Q₁ ∩ Q₂) (f₁ + f₂)) := by
    simpa [constrainedEpigraph_eq_epigraph_withTopRealPart hAddDom] using
      (convexOn_iff_convex_epigraph).1 hConvAdd
  refine ⟨hAddDom, ?_, hConvEpigraph⟩
  -- The global `EReal` extensions supply ambient closedness.
  exact isClosed_constrainedEpigraph_add_inter (hf₁ := hf₁) (hf₂ := hf₂)

/-- The pointwise supremum of two closed convex functions is closed and convex on the
intersection of their feasible sets. -/
theorem max_inter
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ}
    (hf₁ : ClosedConvexOn Q₁ f₁) (hf₂ : ClosedConvexOn Q₂ f₂) :
    ClosedConvexOn (Q₁ ∩ Q₂) (f₁ ⊔ f₂) := by
  have hSupDom : (Q₁ ∩ Q₂) ⊆ dom (f₁ ⊔ f₂) := by
    intro x hx
    have hx₁ : x ∈ dom f₁ := hf₁.subset_withTopEffectiveDomain hx.1
    have hx₂ : x ∈ dom f₂ := hf₂.subset_withTopEffectiveDomain hx.2
    -- On the common feasible set, both values are finite, so their pointwise maximum is finite.
    rw [mem_withTopEffectiveDomain_iff, Pi.sup_apply]
    exact sup_lt_iff.2 ⟨hx₁, hx₂⟩
  refine ⟨hSupDom, ?_, ?_⟩
  · -- The maximum epigraph is literally the intersection of the two constrained epigraphs.
    rw [constrainedEpigraph_sup_eq_inter]
    exact hf₁.isClosed_constrainedEpigraph.inter hf₂.isClosed_constrainedEpigraph
  · -- Convexity is preserved under intersection because the epigraph identity is exact.
    rw [constrainedEpigraph_sup_eq_inter]
    exact hf₁.convex_constrainedEpigraph.inter hf₂.convex_constrainedEpigraph

end ClosedConvexOn

/-- A function is a closed convex function when it is closed and convex on its effective domain. -/
abbrev ClosedConvexFunction (f : X → WithTop ℝ) : Prop :=
  ClosedConvexOn (dom f) f

/-- Every weak sublevel set at a real height of a closed convex `WithTop ℝ`-valued
function is closed and convex. -/
theorem ClosedConvexFunction.isClosed_convex_sublevelSet
    {f : X → WithTop ℝ} (hf : ClosedConvexFunction f) (β : ℝ) :
    IsClosed {x | f x ≤ β} ∧ Convex ℝ {x | f x ≤ β} := by
  have hβ_top : (β : WithTop ℝ) < ⊤ := by simp
  -- The weak sublevel is the horizontal slice of the constrained epigraph at height β.
  have hclosed_set :
      {x | f x ≤ β} = (fun x : X ↦ (x, β)) ⁻¹' constrainedEpigraph (dom f) f := by
    ext x
    constructor
    · intro hx
      have hxdom : x ∈ dom f := lt_of_le_of_lt hx hβ_top
      exact ⟨hxdom, hx⟩
    · rintro ⟨_, hx⟩
      exact hx
  -- On the effective domain, the finite real part describes the same weak sublevel.
  have hconvex_set :
      {x | f x ≤ β} = {x ∈ dom f | withTopRealPart f x ≤ β} := by
    ext x
    constructor
    · intro hx
      have hxdom : x ∈ dom f := lt_of_le_of_lt hx hβ_top
      exact ⟨hxdom, (withTopRealPart_le_iff hxdom).2 hx⟩
    · rintro ⟨hxdom, hxβ⟩
      exact (withTopRealPart_le_iff hxdom).1 hxβ
  refine ⟨?_, ?_⟩
  · rw [hclosed_set]
    exact IsClosed.preimage (continuous_id.prodMk continuous_const)
      (ClosedConvexOn.isClosed_constrainedEpigraph hf)
  · rw [hconvex_set]
    exact (ClosedConvexOn.convexOn_withTopRealPart hf).convex_le β

/-- A continuous real-valued function convex on the whole real module `X` equipped with a
topology is a closed convex function after pointwise coercion to `WithTop ℝ`. Its effective
domain is all of `X`, and its usual epigraph is closed and convex in `X × ℝ`. -/
theorem closedConvexFunction_coe_of_convexOn_continuous
    {f : X → ℝ}
    (hf_convex : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) :
    ClosedConvexFunction (fun x ↦ (f x : WithTop ℝ)) := by
  let g : X → WithTop ℝ := fun x ↦ (f x : WithTop ℝ)
  have hconstrained :
      constrainedEpigraph (dom g) g =
        {p : X × ℝ | p.1 ∈ dom g ∧ withTopRealPart g p.1 ≤ p.2} :=
    constrainedEpigraph_eq_epigraph_withTopRealPart (subset_rfl : dom g ⊆ dom g)
  refine ⟨subset_rfl, ?_, ?_⟩
  · rw [hconstrained]
    simpa [withTopEffectiveDomain, withTopRealPart, g] using
      IsClosed.epigraph isClosed_univ hf_cont.continuousOn
  · rw [hconstrained]
    simpa [withTopEffectiveDomain, withTopRealPart, g] using hf_convex.convex_epigraph

end

section

open Filter WithTopConvexAnalysis
open scoped BigOperators Pointwise Topology

variable {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  {α₁ α₂ : ℝ}

/-- Strictly positive scalar multiplication preserves the closedness and convexity of the
epigraph of a closed convex function. -/
lemma ClosedConvexFunction.pos_smul
    (f : X → WithTop ℝ) (hf : ClosedConvexFunction f) {α : ℝ} (hα : 0 < α) :
    ClosedConvexFunction ((α : WithTop ℝ) • f) := by
  let g : X → WithTop ℝ := ((α : WithTop ℝ) • f)
  have hdom : dom g = dom f := by
    ext x
    exact mem_dom_smul_iff_of_pos f hα
  have hdomSubset : dom f ⊆ dom g := by
    intro x hx
    rwa [hdom]
  have hConvBase : ConvexOn ℝ (dom f) (fun x ↦ α * withTopRealPart f x) :=
    hf.convexOn_withTopRealPart.smul hα.le
  have hConvScaled : ConvexOn ℝ (dom f) (withTopRealPart g) := by
    refine hConvBase.congr fun x _ ↦ ?_
    exact (ClosedConvexOn.withTopRealPart_smul_of_mem_feasible
      (f := f) (β := α) (x := x)).symm
  let rescale : X × ℝ → X × ℝ := fun p ↦ (p.1, p.2 / α)
  have hRescale : Continuous rescale := by
    continuity
  have hClosedScaled : IsClosed (constrainedEpigraph (dom f) g) := by
    -- Positive vertical scaling turns the new epigraph into a continuous preimage of the original
    -- constrained epigraph.
    convert hf.isClosed_constrainedEpigraph.preimage hRescale using 1
    ext p
    constructor
    · rintro ⟨hpDom, hp⟩
      have hpDomScaled : p.1 ∈ dom g := by
        rwa [hdom]
      have hscaled : α * withTopRealPart f p.1 ≤ p.2 := by
        have hreal : withTopRealPart g p.1 ≤ p.2 :=
          (withTopRealPart_le_iff hpDomScaled).2 hp
        simpa only [g, ClosedConvexOn.withTopRealPart_smul_of_mem_feasible] using hreal
      have hbase : withTopRealPart f p.1 ≤ p.2 / α := by
        exact (le_div_iff₀ hα).2 (by simpa [mul_comm] using hscaled)
      change rescale p ∈ constrainedEpigraph (dom f) f
      exact mem_constrainedEpigraph_iff.mpr ⟨hpDom, (withTopRealPart_le_iff hpDom).1 hbase⟩
    · intro hp
      change rescale p ∈ constrainedEpigraph (dom f) f at hp
      obtain ⟨hpDom, hpIneq⟩ := mem_constrainedEpigraph_iff.mp hp
      have hpDomScaled : p.1 ∈ dom g := by
        rwa [hdom]
      have hbase : withTopRealPart f p.1 ≤ p.2 / α :=
        (withTopRealPart_le_iff hpDom).2 hpIneq
      have hscaled : α * withTopRealPart f p.1 ≤ p.2 := by
        simpa [mul_comm] using (le_div_iff₀ hα).1 hbase
      refine ⟨hpDom, ?_⟩
      apply (withTopRealPart_le_iff hpDomScaled).1
      simpa only [g, ClosedConvexOn.withTopRealPart_smul_of_mem_feasible] using hscaled
  have hConvEpi : Convex ℝ (constrainedEpigraph (dom f) g) := by
      -- Once the scaled finite real part is normalized, convexity is exactly the usual epigraph
      -- reformulation on `dom f`.
    simpa [constrainedEpigraph_eq_epigraph_withTopRealPart hdomSubset] using
      (convexOn_iff_convex_epigraph).1 hConvScaled
  refine ⟨fun x hx ↦ hx, ?_, ?_⟩
  · change IsClosed (constrainedEpigraph (dom g) g)
    simpa only [hdom] using hClosedScaled
  · change Convex ℝ (constrainedEpigraph (dom g) g)
    simpa only [hdom] using hConvEpi

/-- The constant zero `WithTop ℝ`-valued function is closed and convex. -/
theorem ClosedConvexFunction.zero : ClosedConvexFunction (fun _ : X ↦ (0 : WithTop ℝ)) := by
  -- The zero function is the coercion of a continuous convex real-valued function.
  simpa only [WithTop.coe_zero] using
    (closedConvexFunction_coe_of_convexOn_continuous
      (f := fun _ : X ↦ (0 : ℝ)) (convexOn_const 0 convex_univ) continuous_const)

/-- The nonnegative weighted pointwise sum of two closed convex functions is again a closed convex
function. -/
theorem ClosedConvexFunction.nonneg_weighted_add
    {f₁ f₂ : X → WithTop ℝ}
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) :
    ClosedConvexFunction ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · -- When both weights vanish, the canonical pointwise sum is the constant zero function.
      simp only [WithTop.coe_zero, zero_smul, add_zero]
      change ClosedConvexFunction (fun _ : X ↦ (0 : WithTop ℝ))
      exact ClosedConvexFunction.zero
    · -- With one vanishing weight, only the positive-scalar transport of the surviving summand
      -- remains.
      simpa using ClosedConvexFunction.pos_smul f₂ hf₂ hα₂_pos
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · -- The symmetric one-weight-zero branch reduces to the same positive-scalar transport.
      simpa using ClosedConvexFunction.pos_smul f₁ hf₁ hα₁_pos
    · have hscaled₁ : ClosedConvexFunction ((α₁ : WithTop ℝ) • f₁) :=
        ClosedConvexFunction.pos_smul f₁ hf₁ hα₁_pos
      have hscaled₂ : ClosedConvexFunction ((α₂ : WithTop ℝ) • f₂) :=
        ClosedConvexFunction.pos_smul f₂ hf₂ hα₂_pos
      have hdom₁ : dom ((α₁ : WithTop ℝ) • f₁) = dom f₁ := by
        ext x
        simpa using (mem_dom_smul_iff_of_pos f₁ hα₁_pos : x ∈ dom ((α₁ : WithTop ℝ) • f₁) ↔ x ∈ dom f₁)
      have hdom₂ : dom ((α₂ : WithTop ℝ) • f₂) = dom f₂ := by
        ext x
        simpa using (mem_dom_smul_iff_of_pos f₂ hα₂_pos : x ∈ dom ((α₂ : WithTop ℝ) • f₂) ↔ x ∈ dom f₂)
      have hdomAdd :
          dom (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) = dom f₁ ∩ dom f₂ := by
        exact withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos hα₁_pos hα₂_pos
      -- The positive branch is exactly the addition theorem on the common effective domain.
      change
        ClosedConvexOn
          (dom (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)))
          (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
      simpa [hdom₁, hdom₂, hdomAdd] using ClosedConvexOn.add_inter hscaled₁ hscaled₂

/-- A finite pointwise weighted sum is closed and convex if the weights on its index set are
nonnegative and the corresponding summands are closed and convex. -/
theorem ClosedConvexFunction.finset_nonneg_weighted_sum
    {ι : Type*} (s : Finset ι) {weights : ι → ℝ} {f : ι → X → WithTop ℝ}
    (hweights : ∀ i ∈ s, 0 ≤ weights i)
    (hf : ∀ i ∈ s, ClosedConvexFunction (f i)) :
    ClosedConvexFunction (fun x ↦ ∑ i ∈ s, (weights i : WithTop ℝ) * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (ClosedConvexFunction.zero (X := X))
  | insert a s ha ih =>
    have hs := ih
      (fun i hi ↦ hweights i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    -- Give the tail coefficient one in the binary weighted-add law.
    have hsum := ClosedConvexFunction.nonneg_weighted_add
      (hf a (Finset.mem_insert_self a s)) hs
      (hweights a (Finset.mem_insert_self a s)) zero_le_one
    change ClosedConvexFunction (fun x ↦
      (weights a : WithTop ℝ) * f a x +
        ((1 : ℝ) : WithTop ℝ) * ∑ i ∈ s, (weights i : WithTop ℝ) * f i x) at hsum
    simpa only [Finset.sum_insert ha, WithTop.coe_one, one_mul] using hsum

namespace WithTopConvexAnalysis

/-- With nonnegative weights, the finite real part of the restricted weighted sum is convex
and lower semicontinuous on the common effective domain `dom f₁ ∩ dom f₂`. -/
theorem weightedAdd_nonneg_convexOn_lowerSemicontinuousOn
    (f₁ f₂ : X → WithTop ℝ)
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) :
    ConvexOn ℝ (dom f₁ ∩ dom f₂) (withTopRealPart (weightedAdd α₁ α₂ f₁ f₂)) ∧
      LowerSemicontinuousOn (withTopRealPart (weightedAdd α₁ α₂ f₁ f₂)) (dom f₁ ∩ dom f₂) := by
  have hScaled₁ := ClosedConvexOn.nonneg_smul_convexOn_lowerSemicontinuousOn
    (hf := hf₁) hα₁
  have hScaled₂ := ClosedConvexOn.nonneg_smul_convexOn_lowerSemicontinuousOn
    (hf := hf₂) hα₂
  have hConv₁ :
      ConvexOn ℝ (dom f₁ ∩ dom f₂) (withTopRealPart (((α₁ : WithTop ℝ) • f₁))) := by
    -- Restrict the first scaled summand from `dom f₁` to the common effective domain.
    refine ⟨hf₁.convex.inter hf₂.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hScaled₁.1.2 hx.1 hy.1 ha hb hab
  have hConv₂ :
      ConvexOn ℝ (dom f₁ ∩ dom f₂) (withTopRealPart (((α₂ : WithTop ℝ) • f₂))) := by
    -- Restrict the second scaled summand from `dom f₂` to the same common domain.
    refine ⟨hf₁.convex.inter hf₂.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hScaled₂.1.2 hx.2 hy.2 ha hb hab
  have hLsc₁ :
      LowerSemicontinuousOn (withTopRealPart (((α₁ : WithTop ℝ) • f₁))) (dom f₁ ∩ dom f₂) := by
    -- Lower semicontinuity restricts along the smaller common-domain filter.
    intro x hx
    exact (hScaled₁.2 x hx.1).mono fun _ hy ↦ hy.1
  have hLsc₂ :
      LowerSemicontinuousOn (withTopRealPart (((α₂ : WithTop ℝ) • f₂))) (dom f₁ ∩ dom f₂) := by
    -- The same restriction argument applies to the second scaled summand.
    intro x hx
    exact (hScaled₂.2 x hx.2).mono fun _ hy ↦ hy.2
  refine ⟨?_, ?_⟩
  · -- First prove convexity for the canonical scaled sum, then rewrite it back to `weightedAdd`.
    refine (hConv₁.add hConv₂).congr ?_
    intro x hx
    calc
      withTopRealPart (((α₁ : WithTop ℝ) • f₁)) x +
          withTopRealPart (((α₂ : WithTop ℝ) • f₂)) x
          = α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x := by
              rw [ClosedConvexOn.withTopRealPart_smul_of_mem_feasible,
                ClosedConvexOn.withTopRealPart_smul_of_mem_feasible]
      _ = withTopRealPart (weightedAdd α₁ α₂ f₁ f₂) x := by
            symm
            exact realPart_weightedAdd f₁ f₂ hx
  · intro x hx
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq ((hLsc₁.add hLsc₂) x hx) hx
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    change withTopRealPart ((α₁ : WithTop ℝ) • f₁) y +
      withTopRealPart ((α₂ : WithTop ℝ) • f₂) y =
        withTopRealPart (weightedAdd α₁ α₂ f₁ f₂) y
    rw [ClosedConvexOn.withTopRealPart_smul_of_mem_feasible,
      ClosedConvexOn.withTopRealPart_smul_of_mem_feasible, realPart_weightedAdd f₁ f₂ hy]

end WithTopConvexAnalysis

/-- The restricted weighted sum on `dom f₁ ∩ dom f₂` has a closed convex epigraph when both
functions are closed convex and both weights are strictly positive. -/
theorem ClosedConvexFunction.weightedAdd
    (f₁ f₂ : X → WithTop ℝ)
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) :
    ClosedConvexFunction (WithTopConvexAnalysis.weightedAdd α₁ α₂ f₁ f₂) := by
  simpa [weightedAdd_eq_pointwise_of_pos f₁ f₂ hα₁ hα₂] using
    ClosedConvexFunction.nonneg_weighted_add hf₁ hf₂ hα₁.le hα₂.le

end
