/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Analysis.Convex.FiniteEpigraph
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-!
# The effective epigraph of a Fenchel dual

For a `WithTop ℝ`-valued function with nonempty effective domain, the effective
epigraph of its Fenchel dual is the intersection of the closed affine halfspaces
obtained by fixing a point of the primal effective domain in the defining
supremum. It is therefore closed and convex. An empty primal effective domain
gives an everywhere negative-infinite dual with empty effective epigraph.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 6.1.1.
-/

public section

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f` has empty effective domain, then its Fenchel dual is identically `⊥`. -/
lemma fenchelDual_eq_bot_of_not_dom_nonempty
    {f : E → WithTop ℝ} (hdom : ¬ (dom f).Nonempty) :
    ∀ s : E, (f⋆) s = ⊥ := by
  intro s
  -- Outside `dom f`, every primal value is `⊤`, so each maximand in the Fenchel supremum is `⊥`.
  rw [fenchelDual_apply]
  refine le_antisymm ?_ bot_le
  refine iSup_le fun x ↦ ?_
  have hx_top : f x = ⊤ := by
    apply top_unique
    exact le_of_not_gt (fun hx ↦ hdom ⟨x, hx⟩)
  rw [hx_top]
  change (inner ℝ s x : EReal) - (⊤ : EReal) ≤ ⊥
  simp

/-- When `dom f` is nonempty, membership in the effective epigraph of `f⋆` is equivalent
to satisfying all support halfspace inequalities. -/
lemma mem_effectiveEpigraph_fenchelDual_iff_forall_support_le
    {f : E → WithTop ℝ} (hdom : (dom f).Nonempty) {p : E × ℝ} :
    p ∈ effectiveEpigraph (f⋆) ↔
      ∀ x : E, (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2 := by
  constructor
  · intro hp
    rcases mem_effectiveEpigraph_iff.mp hp with ⟨_, hp₂⟩
    -- Rewrite the dual value as a supremum and compare each support term with the epigraph height.
    rw [fenchelDual_apply] at hp₂
    exact fun x ↦
      le_trans
        (le_iSup (fun y : E ↦ (inner ℝ p.1 y : EReal) - withTopToEReal (f y)) x)
        hp₂
  · intro hp
    rcases hdom with ⟨x, hx⟩
    have hdual_le : (f⋆) p.1 ≤ p.2 := by
      -- The support inequalities exactly bound the defining supremum for `(f⋆) p.1`.
      rw [fenchelDual_apply]
      exact iSup_le hp
    have hdual_ne_top : (f⋆) p.1 ≠ ⊤ := by
      -- Any value bounded by the finite height `p.2` is not `⊤`.
      exact ne_of_lt (lt_of_le_of_lt hdual_le (by simp))
    have hdual_ne_bot : (f⋆) p.1 ≠ ⊥ :=
      fenchelDual_ne_bot_of_mem_dom (f := f) (s := p.1) hx
    -- The nonempty primal domain rules out `⊥`, and the support bounds rule out `⊤`.
    exact mem_effectiveEpigraph_iff.mpr
      ⟨⟨hdual_ne_top, hdual_ne_bot⟩, hdual_le⟩

/-- Each Fenchel support halfspace is closed and convex, including the whole-space
halfspace associated with an infinite primal value. -/
lemma fenchelDual_support_halfspace_closed_convex
    {f : E → WithTop ℝ} (x : E) :
    IsClosed {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} ∧
      Convex ℝ {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} := by
  by_cases hx : x ∈ dom f
  · let c : ℝ := withTopRealPart f x
    have hset :
        {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} =
          {p : E × ℝ | inner ℝ p.1 x ≤ p.2 + c} := by
      ext p
      -- On `dom f`, the `EReal` support inequality is just the corresponding real affine bound.
      rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hx]
      constructor
      · intro hp
        have hp' : inner ℝ p.1 x - c ≤ p.2 := by
          exact_mod_cast hp
        exact (sub_le_iff_le_add).1 hp'
      · intro hp
        have hp' : inner ℝ p.1 x - c ≤ p.2 :=
          (sub_le_iff_le_add).2 hp
        exact_mod_cast hp'
    have hconv :
        ConvexOn ℝ Set.univ (fun s : E ↦ inner ℝ s x - c) := by
      -- The support slice is an affine real function, hence convex on the whole space.
      refine ⟨convex_univ, ?_⟩
      intro y _ z _ a b _ _ hab
      dsimp
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [congrArg (fun t : ℝ ↦ t * c) hab]
    have hcont : Continuous (fun s : E ↦ inner ℝ s x - c) := by
      -- The support slice is continuous because it is linear plus a constant.
      continuity
    constructor
    · -- The support halfspace is the preimage of a closed interval under a continuous affine map.
      rw [hset]
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        IsClosed.epigraph isClosed_univ hcont.continuousOn
    · -- Convexity follows by checking the affine inequality on convex combinations.
      rw [hset]
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hconv.convex_epigraph
  · have hx_top : f x = ⊤ := by
      have hx' : ¬ f x < ⊤ := by
        simpa [withTopEffectiveDomain] using hx
      exact top_unique (le_of_not_gt hx')
    have hset_univ :
        {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} = Set.univ := by
      ext p
      rw [hx_top]
      change ((inner ℝ p.1 x : EReal) - (⊤ : EReal) ≤ p.2) ↔ True
      simp
    constructor
    · -- Outside `dom f`, the support halfspace is all of `E × ℝ`.
      rw [hset_univ]
      exact isClosed_univ
    · -- The whole space is convex.
      rw [hset_univ]
      exact convex_univ

/-- When `dom f` is nonempty, the effective epigraph of `f⋆` is the intersection of
its support halfspaces. -/
lemma effectiveEpigraph_fenchelDual_eq_iInter_support_halfspaces
    {f : E → WithTop ℝ} (hdom : (dom f).Nonempty) :
    effectiveEpigraph (f⋆) =
      ⋂ x : E, {p : E × ℝ | (inner ℝ p.1 x : EReal) - withTopToEReal (f x) ≤ p.2} := by
  ext p
  -- Unpack epigraph membership into the family of support inequalities, then rewrite as `iInter`.
  rw [mem_effectiveEpigraph_fenchelDual_iff_forall_support_le (f := f) hdom]
  simp [Set.mem_ofPred_eq]

/-- The Fenchel dual of any `WithTop ℝ`-valued function has a closed and convex
effective epigraph. -/
theorem fenchelDual_effectiveEpigraph_closed_convex
    (f : E → WithTop ℝ) :
    IsClosed (effectiveEpigraph (f⋆)) ∧
      Convex ℝ (effectiveEpigraph (f⋆)) := by
  by_cases hdom : (dom f).Nonempty
  · -- Rewrite the epigraph as an intersection of support halfspaces.
    rw [effectiveEpigraph_fenchelDual_eq_iInter_support_halfspaces (f := f) hdom]
    constructor
    · exact isClosed_iInter fun x ↦ (fenchelDual_support_halfspace_closed_convex (f := f) x).1
    · exact convex_iInter fun x ↦ (fenchelDual_support_halfspace_closed_convex (f := f) x).2
  · have hdual_bot : ∀ s : E, (f⋆) s = ⊥ :=
      fenchelDual_eq_bot_of_not_dom_nonempty (f := f) hdom
    have hepigraph_empty : effectiveEpigraph (f⋆) = (∅ : Set (E × ℝ)) := by
      ext p
      -- If `(f⋆)` is identically `⊥`, then its effective domain is empty.
      constructor
      · intro hp
        rcases mem_effectiveEpigraph_iff.mp hp with ⟨hpdom, _⟩
        exact hpdom.2 (hdual_bot p.1)
      · intro hp
        exact False.elim hp
    -- The empty set is both closed and convex.
    rw [hepigraph_empty]
    exact ⟨isClosed_empty, convex_empty⟩

