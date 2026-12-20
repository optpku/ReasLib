/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import ReasLib.Analysis.Convex.RecessionCone.Translation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import ReasLib.Analysis.Convex.WeakClosed

/-!
# Scaled approximations of recession directions

For a nonempty norm-closed convex set in a real inner product space, a
vector is a translation recession direction exactly when it is the strong
limit of points of the set scaled by positive coefficients tending to zero.
A weak limit of such scaled points suffices as well. The strong
approximation uses points along a ray from a fixed point of the set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Filter
open scoped Topology Pointwise

universe u

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- Existence of a sequence in `C` and coefficients in `]0, 1]` tending to `0` whose scaled terms
converge strongly to `x`. -/
@[expose] def HasStrongScaledApproximation (C : Set 𝓗) (x : 𝓗) : Prop :=
  ∃ xSeq : ℕ → C, ∃ α : ℕ → Set.Ioc (0 : ℝ) 1,
    Tendsto (fun n ↦ (α n : ℝ)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n ↦ (α n : ℝ) • (xSeq n : 𝓗)) atTop (𝓝 x)

/-- Existence of a sequence in `C` and coefficients in `]0, 1]` tending to `0` whose scaled terms
converge weakly to `x`. -/
@[expose] def HasWeakScaledApproximation (C : Set 𝓗) (x : 𝓗) : Prop :=
  ∃ xSeq : ℕ → C, ∃ α : ℕ → Set.Ioc (0 : ℝ) 1,
    Tendsto (fun n ↦ (α n : ℝ)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ 𝓗 ((α n : ℝ) • (xSeq n : 𝓗))) atTop
        (𝓝 (toWeakSpace ℝ 𝓗 x))

/-- The coefficients `1 / (n + 1)` belong to `]0, 1]`. -/
private lemma inv_nat_add_one_mem_Ioc (n : ℕ) : (1 / (n + 1 : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · -- Positivity of the reciprocal gives the left endpoint condition.
    positivity
  · -- The denominator is at least `1`, so its reciprocal is at most `1`.
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (1 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num) hn
    simpa using hinv

/-- For a nonempty convex set, a recession direction has a strong scaled approximation
given by the points `((n + 1) • x + y)` and coefficients `1 / (n + 1)`. -/
lemma hasStrongScaledApproximation_of_mem_recessionCone {C : Set 𝓗} {x : 𝓗}
    (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C) (hx : x ∈ translationRecessionCone C) :
    HasStrongScaledApproximation C x := by
  rcases hC_nonempty with ⟨y, hy⟩
  have hxSeq_mem : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) • x + y) ∈ C := by
    intro n
    exact nat_ray_point_mem_of_mem_recessionCone hC_convex hx hy (n + 1)
  have hα_tendsto : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hscaled_model :
      ∀ n : ℕ,
        (1 / (n + 1 : ℝ)) • ((((n + 1 : ℕ) : ℝ) • x) + y) =
          x + (1 / (n + 1 : ℝ)) • y := by
    intro n
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    -- The chosen scaling cancels the factor `(n + 1)` and leaves the remainder on `y`.
    calc
      (1 / (n + 1 : ℝ)) • ((((n + 1 : ℕ) : ℝ) • x) + y)
          = ((1 / (n + 1 : ℝ)) * ((n + 1 : ℕ) : ℝ)) • x
              + (1 / (n + 1 : ℝ)) • y := by
                rw [smul_add, smul_smul]
      _ = x + (1 / (n + 1 : ℝ)) • y := by
        have hmul : (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) = 1 := by
          field_simp [hne]
        have hfirst :
            ((1 / (n + 1 : ℝ)) * ((n + 1 : ℕ) : ℝ)) • x = (1 : ℝ) • x := by
          exact congrArg (fun t : ℝ ↦ t • x) (by simpa [one_div] using hmul)
        calc
          ((1 / (n + 1 : ℝ)) * ((n + 1 : ℕ) : ℝ)) • x + (1 / (n + 1 : ℝ)) • y
              = (1 : ℝ) • x + (1 / (n + 1 : ℝ)) • y := by
                  rw [hfirst]
          _ = x + (1 / (n + 1 : ℝ)) • y := by
            simp
  let xSeq : ℕ → C := fun n ↦ ⟨(((n + 1 : ℕ) : ℝ) • x + y), hxSeq_mem n⟩
  let α : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦ ⟨1 / (n + 1 : ℝ), inv_nat_add_one_mem_Ioc n⟩
  refine ⟨xSeq, α, ?_, ?_⟩
  · -- The scalar coefficients converge to `0`.
    simpa [α] using hα_tendsto
  · -- After rewriting the scaled model sequence, only the vanishing `y`-tail remains.
    have hscaled_y :
        Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) • y) atTop (𝓝 ((0 : ℝ) • y)) := by
      simpa using hα_tendsto.smul_const y
    have hsum :
        Tendsto (fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • y) atTop
          (𝓝 (x + (0 : ℝ) • y)) := by
      exact tendsto_const_nhds.add hscaled_y
    have hseq_eq :
        (fun n : ℕ ↦ (α n : ℝ) • (xSeq n : 𝓗)) =
          fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • y := by
      funext n
      simpa [xSeq, α] using hscaled_model n
    rw [hseq_eq]
    simpa using hsum

/-- A strong scaled approximation is also a weak scaled approximation with the same
points and coefficients. -/
lemma hasWeakScaledApproximation_of_hasStrongScaledApproximation {C : Set 𝓗} {x : 𝓗}
    (hApprox : HasStrongScaledApproximation C x) :
    HasWeakScaledApproximation C x := by
  rcases hApprox with ⟨xSeq, α, hα, hstrong⟩
  refine ⟨xSeq, α, hα, ?_⟩
  -- Compose the strong limit with the canonical continuous map to the weak space.
  simpa [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
    (((toWeakSpaceCLM ℝ 𝓗).continuous.tendsto x).comp hstrong)

/-- For a norm-closed convex set `C`, a weak scaled approximation to `x` forces every
translate `x + y` with `y ∈ C` back into `C`, so `x` is a recession direction. -/
lemma mem_recessionCone_of_hasWeakScaledApproximation {C : Set 𝓗} {x : 𝓗}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hApprox : HasWeakScaledApproximation C x) :
    x ∈ translationRecessionCone C := by
  rcases hApprox with ⟨xSeq, α, hα, hweak⟩
  rw [mem_translationRecessionCone_iff]
  intro z hz
  rcases Set.mem_add.1 hz with ⟨w, hw, y, hy, rfl⟩
  have hwx : w = x := by
    simpa using hw
  subst w
  let u : ℕ → 𝓗 := fun n ↦ (α n : ℝ) • (xSeq n : 𝓗) + (1 - (α n : ℝ)) • y
  have hu_mem : ∀ n : ℕ, u n ∈ C := by
    intro n
    have hα_nonneg : 0 ≤ (α n : ℝ) := (α n).2.1.le
    have hα_le_one : (α n : ℝ) ≤ 1 := (α n).2.2
    have hOneSub_nonneg : 0 ≤ 1 - (α n : ℝ) := by
      linarith
    -- Each `u n` is a convex combination of `xSeq n ∈ C` and the fixed base point `y ∈ C`.
    exact (convex_iff_add_mem.1 hC_convex) (xSeq n).property hy hα_nonneg hOneSub_nonneg
      (by ring)
  have hOneSub_tendsto : Tendsto (fun n : ℕ ↦ 1 - (α n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    -- The complementary coefficients converge to `1`.
    simpa using (tendsto_const_nhds.sub hα)
  have hy_strong :
      Tendsto (fun n : ℕ ↦ (1 - (α n : ℝ)) • y) atTop (𝓝 ((1 : ℝ) • y)) := by
    -- Scaling a constant vector by coefficients tending to `1` converges strongly to `y`.
    simpa using hOneSub_tendsto.smul_const y
  have hy_weak :
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ 𝓗 ((1 - (α n : ℝ)) • y)) atTop
        (𝓝 (toWeakSpace ℝ 𝓗 y)) := by
    -- Strong convergence transports to weak convergence through `toWeakSpaceCLM`.
    simpa [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      (((toWeakSpaceCLM ℝ 𝓗).continuous.tendsto ((1 : ℝ) • y)).comp hy_strong)
  have hu_weak :
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ 𝓗 (u n)) atTop
        (𝓝 (toWeakSpace ℝ 𝓗 (x + y))) := by
    -- Adding the two weakly convergent pieces gives the target weak limit `x + y`.
    simpa only [u, map_add] using hweak.add hy_weak
  -- Closed convexity now returns the weak limit of the sequence `u n ∈ C`.
  exact hC_closed.mem_of_tendsto_weakly hC_convex hu_mem hu_weak

/-- For a nonempty norm-closed convex set `C` and a vector `x`, membership of `x` in
the translation recession cone of `C` is equivalent to the existence of sequences `xₙ ∈ C` and `αₙ ∈ ]0, 1]` with `αₙ → 0`
such that `αₙ • xₙ → x` strongly, and also equivalent to the analogous weak convergence statement.
-/
theorem mem_recessionCone_tfae_exists_scaled_sequence_tendsto (C : Set 𝓗) (x : 𝓗)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    List.TFAE
      [x ∈ translationRecessionCone C, HasStrongScaledApproximation C x, HasWeakScaledApproximation C x] := by
  tfae_have 1 → 2 := by
    intro hx
    exact hasStrongScaledApproximation_of_mem_recessionCone hC_nonempty hC_convex hx
  tfae_have 2 → 3 := by
    intro hstrong
    -- Strong convergence is stronger than weak convergence after transport to `WeakSpace`.
    exact hasWeakScaledApproximation_of_hasStrongScaledApproximation hstrong
  tfae_have 3 → 1 := by
    intro hweak
    -- Closed convexity turns the weak limit of the convex-combination sequence back into `C`.
    exact mem_recessionCone_of_hasWeakScaledApproximation hC_closed hC_convex hweak
  tfae_finish

end Set
