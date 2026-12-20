/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-!
# Stability of strict projection-cycle supports

For finitely many phases, strict support against the origin and every
distinct phase persists under continuous changes of the vertices and normals.
With the cyclic data fixed, the supports vary continuously with the
relaxation factor away from zero. A strict cycle at a positive factor with
a nonzero residual therefore persists at a smaller positive factor with
a nonzero residual.
-/

public section

open scoped RealInnerProductSpace
open Filter

namespace ConsensusADMM.IsStrictProjectionCycle

open ProjectionCycle

universe u
variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support inequalities vary continuously with the relaxation factor away from zero,
so a strict projection cycle remains strict near any nonzero factor. -/
theorem eventually_relaxation {η ν : ZMod N → E} {γ : ℝ} [NeZero N]
    (hγ : γ ≠ 0) (hstrict : IsStrictProjectionCycle γ η ν) :
    ∀ᶠ t in nhds γ, IsStrictProjectionCycle t η ν := by
  obtain ⟨hstrictFirst, hstrictSecond⟩ := isStrictProjectionCycle_iff.mp hstrict
  simp only [strictNonselfSupports_iff] at hstrictFirst hstrictSecond
  have hr (i : ZMod N) : ContinuousAt (fun t : ℝ ↦ residual t ν i) γ := by
    simpa only [residual_apply] using!
      (continuousAt_id.inv₀ hγ).smul (continuousAt_const (y := ν i - ν (i - 1)))
  have hx (i : ZMod N) : ContinuousAt (fun t : ℝ ↦ xVertex t η ν i) γ := by
    simpa only [xVertex_apply] using! (continuousAt_const (y := η i)).add (hr i)
  have ha (i : ZMod N) : ContinuousAt (fun t : ℝ ↦ firstNormal t η ν i) γ := by
    simpa only [firstNormal_apply] using!
      (continuousAt_const (y := η (i - 1) - ν (i - 1))).sub (hx i)
  have hc (i : ZMod N) : ContinuousAt (fun t : ℝ ↦ secondNormal t ν i) γ := by
    simpa only [secondNormal_apply] using!
      (continuousAt_const (y := ν (i - 1))).add (hr i)
  have hfirst : ∀ᶠ t in nhds γ,
      StrictNonselfSupports (xVertex t η ν) (firstNormal t η ν) := by
    simp only [strictNonselfSupports_iff]
    apply (Filter.eventually_all).mpr
    intro i
    have hzero := continuousAt_const.eventually_lt ((ha i).inner (𝕜 := ℝ) (hx i)) (hstrictFirst i).1
    have hpairs : ∀ᶠ t in nhds γ, ∀ j, j ≠ i →
        0 < inner ℝ (firstNormal t η ν i) (xVertex t η ν i - xVertex t η ν j) := by
      apply (Filter.eventually_all).mpr
      intro j
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall fun _ hj ↦ (hj hji).elim
      · exact (continuousAt_const.eventually_lt ((ha i).inner (𝕜 := ℝ) ((hx i).sub (hx j)))
          ((hstrictFirst i).2 j hji)).mono fun _ h _ ↦ h
    exact hzero.and hpairs
  have hsecond : ∀ᶠ t in nhds γ, StrictNonselfSupports η (secondNormal t ν) := by
    simp only [strictNonselfSupports_iff]
    apply (Filter.eventually_all).mpr
    intro i
    have hzero := continuousAt_const.eventually_lt
      ((hc i).inner (𝕜 := ℝ) (continuousAt_const (y := η i))) (hstrictSecond i).1
    have hpairs : ∀ᶠ t in nhds γ, ∀ j, j ≠ i →
        0 < inner ℝ (secondNormal t ν i) (η i - η j) := by
      apply (Filter.eventually_all).mpr
      intro j
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall fun _ hj ↦ (hj hji).elim
      · have hpos := continuousAt_const.eventually_lt
          ((hc i).inner (𝕜 := ℝ) (continuousAt_const (y := η i - η j))) ((hstrictSecond i).2 j hji)
        exact hpos.mono fun _ h _ ↦ h
    exact hzero.and hpairs
  exact (hfirst.and hsecond).mono fun _ ht ↦ isStrictProjectionCycle_iff.mpr ht

/-- Strict cycles persist at a smaller positive factor; their nonzero residual
survives because the multiplier difference is unchanged. -/
theorem exists_smaller_relaxation {η ν : ZMod N → E} {γ : ℝ} [NeZero N]
    (hγ : 0 < γ) (hstrict : IsStrictProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) :
    ∃ t, 0 < t ∧ t < γ ∧ IsStrictProjectionCycle t η ν ∧
      ∃ i, residual t ν i ≠ 0 := by
  have hevent := (eventually_relaxation hγ.ne' hstrict).and (lt_mem_nhds hγ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let t := γ - min ε γ / 2
  have hm : 0 < min ε γ := lt_min hε hγ
  have htpos : 0 < t := by dsimp [t]; nlinarith [min_le_right ε γ]
  have htlt : t < γ := by dsimp [t]; linarith
  have hdist : dist t γ < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htlt)]
    dsimp [t]
    nlinarith [min_le_left ε γ]
  refine ⟨t, htpos, htlt, (hball hdist).1, ?_⟩
  obtain ⟨i, hi⟩ := hnonzero
  refine ⟨i, ?_⟩
  intro hz
  rw [residual_apply] at hz
  have hd : ν i - ν (i - 1) = 0 :=
    (smul_eq_zero.mp hz).resolve_left (inv_ne_zero htpos.ne')
  exact hi (by simp [residual_apply, hd])

end ConsensusADMM.IsStrictProjectionCycle


namespace ConsensusADMM.ProjectionCycle

universe u
variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict support against the origin and every distinct phase persists near `t`
when each vertex and normal of a finite cyclic family varies continuously at `t`. -/
theorem strictNonselfSupports_eventually [NeZero N] {p n : ℝ → ZMod N → E} {t : ℝ}
    (hp : ∀ i, ContinuousAt (fun s ↦ p s i) t)
    (hn : ∀ i, ContinuousAt (fun s ↦ n s i) t)
    (h : StrictNonselfSupports (p t) (n t)) :
    ∀ᶠ s in nhds t, StrictNonselfSupports (p s) (n s) := by
  simp only [strictNonselfSupports_iff] at h ⊢
  apply Filter.eventually_all.mpr
  intro i
  have horigin := continuousAt_const.eventually_lt ((hn i).inner (𝕜 := ℝ) (hp i)) (h i).1
  have hpairs : ∀ᶠ s in nhds t, ∀ j, j ≠ i →
      0 < inner ℝ (n s i) (p s i - p s j) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ hj ↦ (hj hji).elim
    · exact (continuousAt_const.eventually_lt ((hn i).inner (𝕜 := ℝ) ((hp i).sub (hp j)))
        ((h i).2 j hji)).mono fun _ hs _ ↦ hs
  exact horigin.and hpairs

end ConsensusADMM.ProjectionCycle
