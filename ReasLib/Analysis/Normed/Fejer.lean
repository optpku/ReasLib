/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Nonexpansive
public import ReasLib.Analysis.MetricSpace.Fejer
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.Series.Dissipation
import ReasLib.Analysis.Series.PerturbedDescent
import ReasLib.Topology.MetricSpace.InfDist

/-!
# Fejér and quasi-Fejér monotonicity

Iterating a quasinonexpansive map gives a Fejér-monotone sequence relative to
its fixed points under the stated invariance assumptions. Quasi-Fejér
monotonicity allows summable errors in the one-step distance bounds while
still giving convergence of the distances to each comparison point.

A uniform summable error for the squared distances also controls the
squared infimum distance to the comparison set. The infimum distances
converge, and the sequence is bounded when the comparison set is nonempty.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 5.
-/

public section

universe u

/-- For a quasinonexpansive self-map `T` of a subset `D` of a normed additive commutative group,
the ambient Picard orbit starting at `x₀` is Fejér monotone with respect to the ambient image of
the fixed-point set of `T`. -/
theorem IsQuasinonexpansiveOn.fejerMonotone_iterate
    {H : Type u} [NormedAddCommGroup H] {D : Set H}
    (T : D → D) (hT : IsQuasinonexpansiveOn (fun x : D ↦ (T x : H))) (x₀ : D) :
    IsFejerMonotoneWithRespectTo (fun n ↦ (T^[n] x₀ : H))
      (Subtype.val '' Function.fixedPoints T) := by
  intro z hz n
  rcases hz with ⟨y, hyfix, rfl⟩
  have hy : (T y : H) = y :=
    congrArg Subtype.val (Function.mem_fixedPoints_iff.mp hyfix)
  simpa [dist_eq_norm, Function.iterate_succ_apply', Nat.succ_eq_add_one] using
    hT ((T^[n]) x₀) y hy

section

variable {H : Type u} [NormedAddCommGroup H]
variable {C : Set H} {x : ℕ → H}

/-- A sequence `x : ℕ → H` is quasi-Fejér monotone with respect to `C` if for
every `c ∈ C` there is a summable nonnegative error sequence controlling the one-step growth of
the squared distances `‖x n - c‖ ^ 2`. -/
@[expose] def QuasiFejerMonotone (C : Set H) (x : ℕ → H) : Prop :=
  ∀ c ∈ C, ∃ ε : ℕ → NNReal, Summable ε ∧
    ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n

-- Proof sketch: unfold `QuasiFejerMonotone` and specialize the defining quantifiers at the chosen
-- point `c ∈ C`.
/-- A quasi-Fejér-monotone sequence admits a summable nonnegative error sequence at each point of
`C` that controls the one-step squared-distance inequality. -/
theorem QuasiFejerMonotone.exists_summable_sqdist_error (h : QuasiFejerMonotone C x)
    (c : H) (hc : c ∈ C) :
    ∃ ε : ℕ → NNReal, Summable ε ∧
      ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n := by
  -- Specialize the defining witnesses at the chosen comparison point.
  exact h c hc

/-- Fejér monotonicity implies the one-step squared-distance estimate at each comparison point. -/
lemma FejerMonotone.sqdist_step (h : IsFejerMonotoneWithRespectTo x C)
    {c : H} (hc : c ∈ C) (n : ℕ) :
    ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 := by
  -- Rewrite the Fejér inequality into a norm inequality in the ambient additive group.
  have hdist : ‖x (n + 1) - c‖ ≤ ‖x n - c‖ := by
    simpa [dist_eq_norm] using IsFejerMonotoneWithRespectTo.step h c hc n
  -- Square both sides; norms are nonnegative, so the ordered-ring squaring lemma applies.
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hdist

-- Proof sketch: for each `c ∈ C`, use the zero error sequence `ε n = 0`; it is summable, and the
-- Fejér inequality strengthens the corresponding squared-distance estimate.
/-- Every Fejér-monotone sequence is quasi-Fejér monotone with respect to the same set. -/
theorem FejerMonotone.quasiFejerMonotone (h : IsFejerMonotoneWithRespectTo x C) :
    QuasiFejerMonotone C x := by
  intro c hc
  -- Choose the zero error sequence; its summability is immediate.
  refine ⟨fun _ ↦ 0, summable_zero, ?_⟩
  intro n
  -- The squared-distance bridge closes the quasi-Fejér estimate with zero error.
  simpa using FejerMonotone.sqdist_step h hc n

end

open Filter
open scoped NNReal Topology

section

variable {H : Type u} [NormedAddCommGroup H] {C : Set H}

/-- A quasi-Fejér monotone sequence has convergent distances to each
comparison point of the reference set. -/
theorem QuasiFejerMonotone.norm_tendsto {x : ℕ → H} {z : H}
    (hquasi : QuasiFejerMonotone C x) (hz : z ∈ C) :
    ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l) := by
  rcases hquasi.exists_summable_sqdist_error z hz with ⟨ε, hεsumm, hstep⟩
  let α : ℕ → ℝ≥0 := fun n ↦ ⟨‖x n - z‖ ^ 2, sq_nonneg _⟩
  have hrec : ∀ n : ℕ, α (n + 1) + 0 ≤ (1 + 0) * α n + ε n := by
    intro n
    -- The quasi-Fejér step is already the scalar perturbed-descent recursion.
    apply NNReal.coe_le_coe.mp
    simp only [add_zero, one_mul, NNReal.coe_add]
    exact hstep n
  rcases
      tendsto_and_summable_of_summable_perturbed_descent
        (α := α) (β := fun _ ↦ 0) (γ := fun _ ↦ 0) (ε := ε)
        summable_zero hεsumm hrec with
    ⟨⟨l, hα⟩, _⟩
  refine ⟨Real.sqrt l, ?_⟩
  have hαreal :
      Tendsto (fun n ↦ ((α n : ℝ≥0) : ℝ)) atTop (𝓝 (l : ℝ)) :=
    NNReal.tendsto_coe.mpr hα
  have hsqrt :
      Tendsto (fun n ↦ Real.sqrt (((α n : ℝ≥0) : ℝ))) atTop (𝓝 (Real.sqrt (l : ℝ))) :=
    (Real.continuous_sqrt.tendsto _).comp hαreal
  -- Taking square roots converts convergence of squared distances into convergence of distances.
  have hsqrt_apply :
      (fun n ↦ Real.sqrt (((α n : ℝ≥0) : ℝ))) = (fun n ↦ ‖x n - z‖) := by
    funext n
    change Real.sqrt (‖x n - z‖ ^ 2) = ‖x n - z‖
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hsqrt_apply] at hsqrt
  exact hsqrt

/-- For a Fejér-monotone sequence `xₙ` with respect to `C`, the squared distances
from `xₙ` to each of two points `z, x ∈ C` converge to real limits. -/
theorem IsFejerMonotoneWithRespectTo.exists_sqNorm_limits
    (xₙ : ℕ → H) (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) {z x : H} (hz : z ∈ C) (hx : x ∈ C) :
    ∃ a b : ℝ,
      Tendsto (fun n ↦ ‖xₙ n - z‖ ^ 2) atTop (𝓝 a) ∧
        Tendsto (fun n ↦ ‖xₙ n - x‖ ^ 2) atTop (𝓝 b) := by
  rcases FejerMonotone.dist_tendsto hxₙ hz with ⟨az, haz⟩
  rcases FejerMonotone.dist_tendsto hxₙ hx with ⟨ax, hax⟩
  refine ⟨az ^ 2, ax ^ 2, ?_, ?_⟩
  · simpa [dist_eq_norm] using haz.pow 2
  · simpa [dist_eq_norm] using hax.pow 2

end

section

variable {H : Type u} [SeminormedAddCommGroup H]
variable {C : Set H} {x : ℕ → H}

/-- A sequence is uniformly quasi-Fejér monotone with respect to `C` if one summable
nonnegative error sequence bounds the one-step growth of the squared distances to every
point of `C`. -/
@[expose] def UniformQuasiFejerMonotone (C : Set H) (x : ℕ → H) : Prop :=
  ∃ ε : ℕ → ℝ,
    Summable ε ∧
      (∀ n : ℕ, 0 ≤ ε n) ∧
        ∀ c ∈ C, ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n

/-- Uniform quasi-Fejér monotonicity provides a common summable nonnegative error sequence
controlling the one-step squared-distance increments at all points of `C`. -/
theorem UniformQuasiFejerMonotone.exists_summable_sq_error
    (h : UniformQuasiFejerMonotone C x) :
    ∃ ε : ℕ → ℝ,
      Summable ε ∧
        (∀ n : ℕ, 0 ≤ ε n) ∧
          ∀ c ∈ C, ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n := by
  exact h

/-- The distances from a uniformly quasi-Fejér monotone sequence to any point of
its comparison set converge. -/
theorem UniformQuasiFejerMonotone.norm_tendsto {z : H}
    (hquasi : UniformQuasiFejerMonotone C x) (hz : z ∈ C) :
    ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l) := by
  rcases hquasi.exists_summable_sq_error with ⟨ε, hεsumm, hεnonneg, hstep⟩
  obtain ⟨l, hl⟩ := Real.exists_tendsto_of_add_summable_error
    (L := fun n ↦ ‖x n - z‖ ^ 2) (fun _ ↦ sq_nonneg _) hεnonneg hεsumm (hstep z hz)
  refine ⟨Real.sqrt l, ?_⟩
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖x n - z‖ ^ 2)) atTop (𝓝 (Real.sqrt l)) :=
    (Real.continuous_sqrt.tendsto _).comp hl
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

/-- A sequence that is uniformly quasi-Fejér monotone with respect to a nonempty set
has bounded range. -/
theorem UniformQuasiFejerMonotone.isBounded
    (hquasi : UniformQuasiFejerMonotone C x) (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨z, hz⟩ := hC
  obtain ⟨l, hl⟩ := hquasi.norm_tendsto hz
  obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto _ hl).subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨r, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn := Metric.mem_closedBall.mp (hr (Set.mem_range_self n))
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] using hn

/-- For a uniformly quasi-Fejér monotone sequence with respect to a nonempty set,
the same summable nonnegative error bounds the one-step growth of the squared
infimum distances to the set. -/
theorem UniformQuasiFejerMonotone.exists_summable_infDist_sq_error
    (hquasi : UniformQuasiFejerMonotone C x) (hC : C.Nonempty) :
    ∃ ε : ℕ → ℝ,
      Summable ε ∧
        (∀ n : ℕ, 0 ≤ ε n) ∧
          ∀ n : ℕ, Metric.infDist (x (n + 1)) C ^ 2 ≤ Metric.infDist (x n) C ^ 2 + ε n := by
  rcases hquasi.exists_summable_sq_error with ⟨ε, hεsumm, hεnonneg, hstep⟩
  refine ⟨ε, hεsumm, hεnonneg, fun n ↦ ?_⟩
  rw [← sub_le_iff_le_add, Metric.infDist_sq_eq_iInf_dist_sq (x n) C hC]
  change Metric.infDist (x (n + 1)) C ^ 2 - ε n ≤
    sInf (Set.range fun z : C ↦ dist (x n) z ^ 2)
  have hdistances : (Set.range fun z : C ↦ dist (x n) z ^ 2).Nonempty := by
    obtain ⟨z, hz⟩ := hC
    exact ⟨_, Set.mem_range_self (⟨z, hz⟩ : C)⟩
  -- Subtract the common error before taking the infimum of the pointwise bounds.
  apply le_csInf hdistances
  rintro _ ⟨z, rfl⟩
  apply sub_le_iff_le_add.mpr
  have hdist : Metric.infDist (x (n + 1)) C ≤ dist (x (n + 1)) z :=
    Metric.infDist_le_dist_of_mem z.property
  exact ((sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).2 hdist).trans
    (by simpa only [dist_eq_norm] using hstep z z.property n)

/-- The infimum distances from a uniformly quasi-Fejér monotone sequence to its
comparison set converge, including when the comparison set is empty. -/
theorem UniformQuasiFejerMonotone.infDist_tendsto
    (hquasi : UniformQuasiFejerMonotone C x) :
    ∃ l : ℝ, Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 l) := by
  by_cases hC : C.Nonempty
  · rcases hquasi.exists_summable_infDist_sq_error hC with ⟨ε, hεsumm, hεnonneg, hstep⟩
    obtain ⟨l, hl⟩ := Real.exists_tendsto_of_add_summable_error
      (L := fun n ↦ Metric.infDist (x n) C ^ 2) (fun _ ↦ sq_nonneg _) hεnonneg hεsumm hstep
    refine ⟨Real.sqrt l, ?_⟩
    have hsqrt :
        Tendsto (fun n ↦ Real.sqrt (Metric.infDist (x n) C ^ 2)) atTop (𝓝 (Real.sqrt l)) :=
      (Real.continuous_sqrt.tendsto _).comp hl
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg Metric.infDist_nonneg] using hsqrt
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
    exact ⟨0, by simpa only [hCempty, Metric.infDist_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))⟩

end
