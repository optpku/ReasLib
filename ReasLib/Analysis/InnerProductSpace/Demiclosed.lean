/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Lipschitz
import ReasLib.Analysis.InnerProductSpace.Cocoercive.Residual
import ReasLib.Analysis.InnerProductSpace.WeakConvergence

/-!
# Demiclosedness of nonexpansive residuals

`Function.DemiclosedAt` expresses a sequential graph condition for weak convergence
of inputs and norm convergence of outputs. Browder's principle gives this condition
for the residual `Id - T` of a nonexpansive map on a subset of a real Hilbert
space whenever the weak limit belongs to the subset.

In particular, a weak limit in the domain is a fixed point when the residuals
converge to zero in norm. A weakly sequentially closed domain ensures membership
of the limit.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 4.
-/

@[expose] public section

namespace Function

universe u

open Filter

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `T : D → H` is demiclosed at `u` if every sequence in `D` that converges
weakly to some `x ∈ D` and whose image under `T` converges strongly to `u` satisfies `T x = u`. -/
def DemiclosedAt (D : Set H) (T : D → H) (u : H) : Prop :=
  ∀ ⦃xₙ : ℕ → D⦄ ⦃x : D⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ H (xₙ n : H)) atTop (nhds (toWeakSpace ℝ H (x : H))) →
      Tendsto (fun n ↦ T (xₙ n)) atTop (nhds u) →
      T x = u

/-- A map on a subset of a real inner product space is demiclosed if it is demiclosed at every codomain
point. -/
def Demiclosed (D : Set H) (T : D → H) : Prop :=
  ∀ u, DemiclosedAt D T u

/-- Demiclosedness is exactly demiclosedness at each codomain point. -/
theorem demiclosed_iff {D : Set H} {T : D → H} :
    Demiclosed D T ↔ ∀ u, DemiclosedAt D T u := Iff.rfl

end Function

end

section

open Filter
open scoped InnerProductSpace Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma residual_difference_norm_sq_le_two_inner
    {D : Set H} {T : D → H} (hT : LipschitzWith 1 T) {xSeq : ℕ → D} {x : D} :
    ∀ n,
      ‖(((xSeq n : H) - T (xSeq n)) - ((x : H) - T x))‖ ^ 2 ≤
        2 * ⟪(xSeq n : H) - x, (((xSeq n : H) - T (xSeq n)) - ((x : H) - T x))⟫_ℝ := by
  intro n
  have hCoco := (CocoerciveOn.lipschitzWith_one_iff_residualMap_half T).mp hT
  have hbound := CocoerciveOn.ineq hCoco (xSeq n) x
  simp only [residualMap] at hbound
  linarith only [hbound]

variable [CompleteSpace H]

private lemma bounded_range_of_tendsto_toWeakSpace {x : ℕ → H} {y : H}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H y))) :
    Bornology.IsBounded (Set.range x) := by
  let T : ℕ → H →L[ℝ] ℝ := fun n ↦ InnerProductSpace.toDual ℝ H (x n)
  have hB_inj : Function.Injective ((topDualPairing ℝ H).flip) := by
    intro z w hzw
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (DFunLike.congr_fun hzw f)
  have hpointwise : ∀ u : H, ∃ C : ℝ, ∀ n : ℕ, ‖T n u‖ ≤ C := by
    intro u
    have hu_tendsto : Tendsto (fun n ↦ inner ℝ u (x n)) atTop (𝓝 (inner ℝ u y)) := by
      have hEval :=
        (WeakBilin.tendsto_iff_forall_eval_tendsto ((topDualPairing ℝ H).flip) hB_inj).1 hy
          (InnerProductSpace.toDual ℝ H u)
      simpa [LinearMap.flip_apply, topDualPairing_apply, toWeakSpace] using! hEval
    have hu_bounded : Bornology.IsBounded (Set.range fun n ↦ inner ℝ u (x n)) :=
      Metric.isBounded_range_of_tendsto _ hu_tendsto
    rcases isBounded_iff_forall_norm_le.mp hu_bounded with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro n
    have hCn : ‖inner ℝ u (x n)‖ ≤ C := hC _ (Set.mem_range_self n)
    simpa [T, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hCn
  obtain ⟨C, hC⟩ := banach_steinhaus hpointwise
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro z ⟨n, rfl⟩
  have hTn : ‖T n‖ ≤ C := hC n
  change ‖InnerProductSpace.toDual ℝ H (x n)‖ ≤ C at hTn
  rw [(InnerProductSpace.toDual ℝ H).norm_map] at hTn
  exact hTn

private lemma residual_difference_inner_tendsto_zero
    {D : Set H} {T : D → H} {xSeq : ℕ → D} {x : D} {u : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (xSeq n : H)) atTop
      (𝓝 (toWeakSpace ℝ H (x : H))))
    (hu : Tendsto (fun n ↦ (xSeq n : H) - T (xSeq n)) atTop (𝓝 u)) :
    Tendsto
      (fun n ↦ ⟪(xSeq n : H) - x, (((xSeq n : H) - T (xSeq n)) - ((x : H) - T x))⟫_ℝ)
      atTop (𝓝 0) := by
  have hbounded : Bornology.IsBounded (Set.range fun n ↦ (xSeq n : H)) :=
    bounded_range_of_tendsto_toWeakSpace hx
  rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0 + ‖(x : H)‖
  have hC : ∀ n, ‖(xSeq n : H) - x‖ ≤ C := by
    intro n
    calc
      ‖(xSeq n : H) - x‖ ≤ ‖(xSeq n : H)‖ + ‖(x : H)‖ := norm_sub_le _ _
      _ ≤ max C₀ 0 + ‖(x : H)‖ := by
        exact add_le_add (le_trans (hC₀ _ (Set.mem_range_self n)) (le_max_left _ _)) le_rfl
      _ = C := rfl
  have hfixed : Tendsto (fun n ↦ ⟪(xSeq n : H) - x, u - ((x : H) - T x)⟫_ℝ) atTop (𝓝 0) := by
    exact WeakSpace.weakSeqTendsto_iff_forall_inner_sub_tendsto_zero.mp
      (weakSeqTendsto_iff.mpr hx) (u - ((x : H) - T x))
  have hdiff : Tendsto (fun n ↦ (((xSeq n : H) - T (xSeq n)) - u)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (((xSeq n : H) - T (xSeq n)) - u)) atTop (𝓝 (u - u)) := by
      exact hu.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u) atTop (𝓝 u))
    simpa using hsub
  have hnorm_diff : Tendsto (fun n ↦ ‖((xSeq n : H) - T (xSeq n)) - u‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  have hmul : Tendsto (fun n ↦ C * ‖((xSeq n : H) - T (xSeq n)) - u‖) atTop (𝓝 0) := by
    simpa using hnorm_diff.const_mul C
  have hsecond_abs :
      Tendsto (fun n ↦ |⟪(xSeq n : H) - x, ((xSeq n : H) - T (xSeq n)) - u⟫_ℝ|) atTop
        (𝓝 0) := by
    refine squeeze_zero' (f := fun n ↦ |⟪(xSeq n : H) - x, ((xSeq n : H) - T (xSeq n)) - u⟫_ℝ|)
      (g := fun n ↦ C * ‖((xSeq n : H) - T (xSeq n)) - u‖)
      (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ ?_
    · filter_upwards with n
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
    · simpa using hmul
  have hsecond :
      Tendsto (fun n ↦ ⟪(xSeq n : H) - x, ((xSeq n : H) - T (xSeq n)) - u⟫_ℝ) atTop
        (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact hsecond_abs
  have hsplit :
      (fun n ↦ ⟪(xSeq n : H) - x, (((xSeq n : H) - T (xSeq n)) - ((x : H) - T x))⟫_ℝ) =
        fun n ↦
          ⟪(xSeq n : H) - x, u - ((x : H) - T x)⟫_ℝ +
            ⟪(xSeq n : H) - x, ((xSeq n : H) - T (xSeq n)) - u⟫_ℝ := by
    funext n
    rw [show (((xSeq n : H) - T (xSeq n)) - ((x : H) - T x)) =
        (u - ((x : H) - T x)) + (((xSeq n : H) - T (xSeq n)) - u) by abel,
      inner_add_right]
  rw [hsplit]
  simpa using hfixed.add hsecond

/-- Browder demiclosedness for a nonexpansive map `T : D → H` on a subset of a real Hilbert
space. If a sequence in `D` converges weakly to `x ∈ D` and its residuals converge in norm
to `u`, then `(x : H) - T x = u`. -/
public theorem demiclosed_residual_of_nonexpansive
    {D : Set H} {T : D → H} (hT : LipschitzWith 1 T) :
    Function.Demiclosed D (fun x ↦ (x : H) - T x) := by
  intro u xₙ x hweak hu
  have hsq_left :
      Tendsto (fun n ↦ ‖(((xₙ n : H) - T (xₙ n)) - ((x : H) - T x))‖ ^ 2) atTop
        (𝓝 (‖u - ((x : H) - T x)‖ ^ 2)) := by
    have hdiff : Tendsto (fun n ↦ (((xₙ n : H) - T (xₙ n)) - ((x : H) - T x))) atTop
        (𝓝 (u - ((x : H) - T x))) := by
      exact hu.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (x : H) - T x) atTop (𝓝 ((x : H) - T x)))
    simpa using hdiff.norm.pow 2
  have hinner_zero :
      Tendsto
        (fun n ↦ ⟪(xₙ n : H) - x, (((xₙ n : H) - T (xₙ n)) - ((x : H) - T x))⟫_ℝ)
        atTop (𝓝 0) :=
    residual_difference_inner_tendsto_zero hweak hu
  have hsq_right :
      Tendsto
        (fun n ↦ 2 * ⟪(xₙ n : H) - x, (((xₙ n : H) - T (xₙ n)) - ((x : H) - T x))⟫_ℝ)
        atTop (𝓝 0) := by
    simpa using hinner_zero.const_mul 2
  have hnonpos : ‖u - ((x : H) - T x)‖ ^ 2 ≤ 0 := by
    exact le_of_tendsto_of_tendsto hsq_left hsq_right <|
      Eventually.of_forall (residual_difference_norm_sq_le_two_inner hT)
  have hsq_zero : ‖u - ((x : H) - T x)‖ ^ 2 = 0 := by
    exact le_antisymm hnonpos (sq_nonneg ‖u - ((x : H) - T x)‖)
  have hnorm_zero : ‖u - ((x : H) - T x)‖ = 0 := eq_zero_of_pow_eq_zero hsq_zero
  have hzero : u - ((x : H) - T x) = 0 := norm_eq_zero.mp hnorm_zero
  exact (sub_eq_zero.mp hzero).symm

/-- A nonexpansive map `T : D → H` on a subset of a real Hilbert space fixes `x ∈ D` if
a sequence in `D` converges weakly to `x` and its residuals `xₙ - T xₙ` converge in norm
to zero. -/
public theorem LipschitzWith.fixedPoint_of_weak_tendsto_of_residual_tendsto_zero
    {D : Set H} {T : D → H} (hT : LipschitzWith 1 T) {xₙ : ℕ → D} {x : D}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (xₙ n : H)) atTop
      (𝓝 (toWeakSpace ℝ H (x : H))))
    (hres : Tendsto (fun n ↦ (xₙ n : H) - T (xₙ n)) atTop (𝓝 (0 : H))) :
    T x = (x : H) := by
  have hx_residual : (x : H) - T x = (0 : H) :=
    demiclosed_residual_of_nonexpansive hT 0 hweak hres
  exact (sub_eq_zero.mp hx_residual).symm

/-- Browder's demiclosedness principle on a weakly sequentially closed subset `D` of a real
Hilbert space. If `T` is nonexpansive on `D`, a sequence in `D` converging weakly to `x` has
`x ∈ D`. When its residuals `xₙ - T xₙ` converge in norm to `u`, one has `x - T x = u`. -/
public theorem browder_demiclosedness_principle
    {D : Set H} (hD : IsSeqClosed ((toWeakSpace ℝ H) '' D))
    {T : H → H} (hT : LipschitzOnWith 1 T D) {xSeq : ℕ → H} (hxSeq : ∀ n, xSeq n ∈ D)
    {x u : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (xSeq n)) atTop (𝓝 (toWeakSpace ℝ H x)))
    (hu : Tendsto (fun n ↦ xSeq n - T (xSeq n)) atTop (𝓝 u)) :
    x - T x = u := by
  have hxD : x ∈ D := by
    have hxWeakMem : ∀ n, toWeakSpace ℝ H (xSeq n) ∈ ((toWeakSpace ℝ H) '' D) := by
      intro n
      exact ⟨xSeq n, hxSeq n, rfl⟩
    rcases hD hxWeakMem hx with ⟨y, hyD, hyEq⟩
    have hyx : y = x := (toWeakSpace ℝ H).injective hyEq
    simpa [hyx] using hyD
  let T' : D → H := fun z ↦ T z
  have hT' : LipschitzWith 1 T' := hT.to_restrict
  let xSeq' : ℕ → D := fun n ↦ ⟨xSeq n, hxSeq n⟩
  let xD : D := ⟨x, hxD⟩
  have hx' :
      Tendsto (fun n ↦ toWeakSpace ℝ H (xSeq' n : H)) atTop (𝓝 (toWeakSpace ℝ H (xD : H))) := by
    simpa [xSeq', xD] using hx
  have hu' : Tendsto (fun n ↦ (xSeq' n : H) - T' (xSeq' n)) atTop (𝓝 u) := by
    simpa [xSeq', T'] using hu
  simpa [T', xD] using (demiclosed_residual_of_nonexpansive hT') u hx' hu'

end
