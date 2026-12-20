/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Monotone

/-!
# Quantiles of Stieltjes functions

The quantile at level `t` is the infimum of the set where a real Stieltjes
function reaches or exceeds `t`. For a function with tail limits zero and one,
each interior level lies between the left limit and the function value at its
quantile. The quantile is monotone on the open unit interval and is continuous
within that interval almost everywhere for any measure with null singletons.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace StieltjesFunction

/-- The generalized inverse of a real Stieltjes function at level `t` is the infimum of
the superlevel set where the function reaches `t`. -/
noncomputable def quantile (F : StieltjesFunction ℝ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | t ≤ F x}

/-- The quantile at level `t` is the infimum of the weak superlevel set of `F`. -/
theorem quantile_apply (F : StieltjesFunction ℝ) (t : ℝ) :
    F.quantile t = sInf {x : ℝ | t ≤ F x} := by
  rw [quantile]

private theorem quantile_superlevel_bddBelow
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0)) {t : ℝ} (ht0 : 0 < t) :
    BddBelow {x : ℝ | t ≤ F x} := by
  have hsmall : ∀ᶠ x in atBot, F x < t := hbot (Iio_mem_nhds ht0)
  obtain ⟨x, hx⟩ := hsmall.exists
  -- Monotonicity makes any point below the target level a lower bound of the superlevel set.
  refine ⟨x, fun y hy ↦ le_of_not_gt fun hyx ↦ ?_⟩
  exact (not_lt_of_ge (le_trans hy (F.mono hyx.le))) hx

/-- At the generalized inverse of an interior level `t ∈ (0, 1)`, the left limit is
at most `t` and the function value is at least `t`, provided the tail limits are `0` and `1`. -/
theorem quantile_spec
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Function.leftLim F (F.quantile t) ≤ t ∧ t ≤ F (F.quantile t) := by
  let S : Set ℝ := {x : ℝ | t ≤ F x}
  have hS_nonempty : S.Nonempty := by
    -- Proof comment: because `F(x) → 1` at `+∞`, some point reaches the target superlevel.
    have hmem : Set.Ioi t ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds ht1
    have h_eventually : ∀ᶠ x in atTop, t < F x := htop hmem
    obtain ⟨x, hx⟩ := h_eventually.exists
    exact ⟨x, le_of_lt hx⟩
  have hS_bddBelow : BddBelow S := quantile_superlevel_bddBelow F hbot ht0
  change Function.leftLim F (sInf S) ≤ t ∧ t ≤ F (sInf S)
  constructor
  · -- Proof comment: any point strictly left of the infimum lies outside the superlevel set.
    rw [Monotone.leftLim_eq_sSup F.mono]
    refine csSup_le ?_ ?_
    · rcases exists_lt (sInf S) with ⟨x, hx⟩
      exact ⟨F x, ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨x, hxlt, rfl⟩
      by_cases hxt : t ≤ F x
      · have hsInf_le : sInf S ≤ x := csInf_le hS_bddBelow hxt
        exact False.elim (absurd hxlt (not_lt_of_ge hsInf_le))
      · exact le_of_lt (lt_of_not_ge hxt)
  · -- Proof comment: right continuity at the infimum turns the infimum of the superlevel set into
    -- the infimum of its image under `F`.
    have hcont : ContinuousWithinAt F S (sInf S) := by
      refine (F.right_continuous (sInf S)).mono ?_
      intro x hx
      exact csInf_le hS_bddBelow hx
    have hsInf :
        F (sInf S) = sInf (F '' S) :=
      MonotoneOn.map_csInf_of_continuousWithinAt hcont (F.mono.monotoneOn S) hS_nonempty
        hS_bddBelow
    have hlower : t ≤ sInf (F '' S) := by
      refine le_csInf ?_ ?_
      · rcases hS_nonempty with ⟨x, hx⟩
        exact ⟨F x, ⟨x, hx, rfl⟩⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
    simpa [hsInf] using hlower

/-- If a real Stieltjes function tends to `0` at `−∞`, a point at which it reaches a
positive level is at or to the right of the quantile at that level. -/
theorem quantile_le_of_le
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0)) {t : ℝ}
    (ht0 : 0 < t) {x : ℝ} (hx : t ≤ F x) :
    F.quantile t ≤ x :=
  csInf_le (quantile_superlevel_bddBelow F hbot ht0) hx

/-- For a real Stieltjes function with tail limits `0` and `1`, a point is at or to
the right of the quantile at an interior level exactly when its value reaches that level. -/
theorem quantile_le_iff
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {x : ℝ} : F.quantile t ≤ x ↔ t ≤ F x :=
  ⟨fun hx ↦ (F.quantile_spec hbot htop ht0 ht1).2.trans (F.mono hx),
    F.quantile_le_of_le hbot ht0⟩

/-- For a real Stieltjes function with tail limits `0` and `1`, a point below an
interior level lies strictly to the left of the corresponding quantile. -/
theorem lt_quantile_of_lt
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {x : ℝ} (hx : F x < t) :
    x < F.quantile t := by
  by_contra hqx
  have hlevel : t ≤ F x :=
    (F.quantile_spec hbot htop ht0 ht1).2.trans (F.mono (le_of_not_gt hqx))
  exact (not_le_of_gt hx) hlevel

/-- The generalized inverse of a real Stieltjes function with tail limits `0` and `1`
is monotone on the open unit interval. -/
theorem quantile_monotoneOn
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) :
    MonotoneOn F.quantile (Set.Ioo 0 1) := by
  intro t ht s hs hts
  exact F.quantile_le_of_le hbot ht.1 (hts.trans (F.quantile_spec hbot htop hs.1 hs.2).2)

/-- The quantile of a real Stieltjes function with tail limits `0` and `1` is
almost everywhere continuous within `(0, 1)` for any measure with null singletons
restricted to that interval. -/
theorem ae_continuousWithinAt_quantile
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
      ContinuousWithinAt F.quantile (Set.Ioo (0 : ℝ) 1) t := by
  let bad : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 |
    ¬ ContinuousWithinAt F.quantile (Set.Ioo (0 : ℝ) 1) t}
  -- Monotonicity gives countably many discontinuities, and countable sets are null.
  have hbad : bad.Countable :=
    (F.quantile_monotoneOn hbot htop).countable_not_continuousWithinAt
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hbad.ae_notMem μ] with t ht hmem
  by_contra hnot
  exact ht ⟨hmem, hnot⟩

/-- For each interior level of a real Stieltjes function with tail limits `0` and `1`,
there is a real point whose left limit and value enclose that level. -/
theorem exists_quantile
    (F : StieltjesFunction ℝ) (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ q : ℝ, Function.leftLim F q ≤ t ∧ t ≤ F q :=
  ⟨F.quantile t, F.quantile_spec hbot htop ht0 ht1⟩

end StieltjesFunction
