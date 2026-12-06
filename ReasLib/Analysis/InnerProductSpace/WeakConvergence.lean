/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import ReasLib.Analysis.InnerProductSpace.Hyperplane
public import ReasLib.Analysis.InnerProductSpace.Orthonormal
public import ReasLib.Topology.Algebra.Module.WeakSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import ReasLib.Analysis.Normed.UniformBoundedness
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak convergence in real inner product spaces

Weak convergence of sequences can be tested by continuous linear functionals,
and in a Hilbert space by inner products with fixed vectors. For nets in a
Hilbert space it is also equivalent to vanishing distance to every hyperplane
through the limit. Norm convergence is equivalent to weak convergence together
with convergence of the norms. In finite dimension, weak convergence alone
implies norm convergence.

Weakly convergent sequences are norm bounded. Orthonormal sequences converge
weakly to zero while their norms stay equal to one. Every weakly null sequence
of unit vectors has a subsequence asymptotic in norm to an orthonormal sequence.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 2.
-/

open Filter
open scoped Topology

universe u v

namespace InnerProductSpace

/-- A sequence in a real Hilbert space converges strongly to `x` if and only if it
converges weakly to `x` in the canonical weak topology and its norms converge to `‖x‖`. -/
public theorem tendsto_iff_tendsto_weakly_and_tendsto_norm
    {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    (xₙ : ℕ → 𝓗) (x : 𝓗) :
    Tendsto xₙ atTop (𝓝 x) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ 𝓗 (xₙ n)) atTop (𝓝 (toWeakSpace ℝ 𝓗 x)) ∧
        Tendsto (fun n ↦ ‖xₙ n‖) atTop (𝓝 ‖x‖) := by
  constructor
  · intro hx
    constructor
    · simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
        ((toWeakSpaceCLM ℝ 𝓗).continuous.tendsto x).comp hx
    · exact (continuous_norm.tendsto x).comp hx
  · rintro ⟨hWeak, hNorm⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Weak convergence gives convergence of the fixed inner-product coordinate.
    have hInner : Tendsto (fun n ↦ inner ℝ x (xₙ n)) atTop (𝓝 (‖x‖ ^ 2)) := by
      have hEval :=
        ((WeakBilin.eval_continuous ((topDualPairing ℝ 𝓗).flip)
            (innerSL ℝ x)).tendsto (toWeakSpace ℝ 𝓗 x)).comp hWeak
      change Tendsto (fun n ↦ inner ℝ x (xₙ n)) atTop (𝓝 (inner ℝ x x)) at hEval
      simpa only [real_inner_self_eq_norm_sq] using hEval
    -- Expand the squared distances. The norm and inner-product limits cancel.
    have hSqDiffEq :
        (fun n ↦ ‖xₙ n - x‖ ^ 2) =
          (fun n ↦ ‖xₙ n‖ ^ 2 - 2 * inner ℝ x (xₙ n) + ‖x‖ ^ 2) := by
      funext n
      rw [norm_sub_sq_real, real_inner_comm (xₙ n) x]
    have hSqDiff : Tendsto (fun n ↦ ‖xₙ n - x‖ ^ 2) atTop (𝓝 0) := by
      rw [hSqDiffEq]
      have hConst : Tendsto (fun _ : ℕ ↦ ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) :=
        tendsto_const_nhds
      have hSum := ((hNorm.pow 2).sub (hInner.const_mul 2)).add hConst
      have hLimitZero : (‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 : ℝ) = 0 := by
        rw [two_mul, ← sub_sub, sub_self, zero_sub, neg_add_cancel]
      simpa only [hLimitZero] using hSum
    -- Taking square roots recovers the limit of the nonnegative distances.
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSqDiff.sqrt

end InnerProductSpace

section

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A sequence `f : ℕ → H` converges weakly to `fStar` if it converges to `fStar` in
`WeakSpace ℝ H`. -/
public def weakSeqTendsto (f : ℕ → H) (fStar : H) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) atTop (𝓝 (toWeakSpace ℝ H fStar))

/-- Weak sequential convergence is convergence in the canonical weak topology. -/
public theorem weakSeqTendsto_iff {f : ℕ → H} {fStar : H} :
    weakSeqTendsto f fStar ↔
      Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) atTop (𝓝 (toWeakSpace ℝ H fStar)) :=
  Iff.rfl

/-- Transporting a vector to the weak topology preserves evaluation by a continuous
linear functional. -/
private lemma dual_apply_toWeakSpace (ℓ : StrongDual ℝ H) (x : H) :
    ℓ (toWeakSpace ℝ H x) = ℓ x := rfl

/-- A sequence converges weakly to `fStar` if and only if every continuous linear
functional `ℓ` maps it to a scalar sequence converging to `ℓ fStar`. -/
public theorem weakSeqTendsto_iff_forall_dual_apply_tendsto {f : ℕ → H} {fStar : H} :
    weakSeqTendsto f fStar ↔
      ∀ ℓ : StrongDual ℝ H, Tendsto (fun n ↦ ℓ (f n)) atTop (𝓝 (ℓ fStar)) := by
  have hInducing : Topology.IsInducing
      (fun (x : WeakSpace ℝ H) (ℓ : StrongDual ℝ H) ↦ (topDualPairing ℝ H).flip x ℓ) :=
    ⟨rfl⟩
  rw [weakSeqTendsto_iff, hInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [Function.comp_apply, LinearMap.flip_apply, topDualPairing_apply,
    dual_apply_toWeakSpace]

/-- A sequence that converges in norm to `fStar` in a real inner product space
also converges weakly to `fStar`. -/
public theorem Filter.Tendsto.weakSeqTendsto {f : ℕ → H} {fStar : H}
    (h : Tendsto f atTop (𝓝 fStar)) : weakSeqTendsto f fStar := by
  rw [weakSeqTendsto_iff]
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
    ((toWeakSpaceCLM ℝ H).continuous.tendsto fStar).comp h

/-- If `y` converges weakly to `z` and the norm of `x n - y n` tends to zero,
then `x` also converges weakly to `z`. -/
public theorem weakSeqTendsto.of_norm_sub_tendsto_zero {x y : ℕ → H} {z : H}
    (hy : weakSeqTendsto y z)
    (hxy : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 (0 : ℝ))) :
    weakSeqTendsto x z := by
  have hsub : Tendsto (fun n ↦ x n - y n) atTop (𝓝 (0 : H)) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hxy
  have hsubWeak := hsub.weakSeqTendsto
  rw [weakSeqTendsto_iff] at hy hsubWeak ⊢
  simpa only [map_zero, zero_add, ← map_add, sub_add_cancel] using hsubWeak.add hy

/-- In a finite-dimensional real inner product space, a sequence converges weakly to
`fStar` if and only if it converges in norm to `fStar`. -/
public theorem weakSeqTendsto_iff_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    {f : ℕ → H} {fStar : H} :
    weakSeqTendsto f fStar ↔ Tendsto f atTop (𝓝 fStar) := by
  constructor
  · intro h
    rw [weakSeqTendsto_iff] at h
    simpa only [Function.comp_def, LinearEquiv.coe_toContinuousLinearEquiv_symm',
      LinearEquiv.symm_apply_apply] using
      (((toWeakSpace ℝ H).toContinuousLinearEquiv.symm.continuous).tendsto
        (toWeakSpace ℝ H fStar)).comp h
  · exact Filter.Tendsto.weakSeqTendsto

/-- A function between real inner product spaces that is continuous in the weak
topologies sends a sequence converging weakly to `q` to a sequence converging weakly
to `F q`. -/
public theorem Continuous.weakSeqTendsto_map {Q : Type u} {Y : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : Q → Y} (hF : Continuous (WeakSpace.mapFun F))
    {f : ℕ → Q} {q : Q} (hf : weakSeqTendsto f q) :
    weakSeqTendsto (fun n ↦ F (f n)) (F q) := by
  rw [weakSeqTendsto_iff] at hf ⊢
  simpa only [Function.comp_def, WeakSpace.mapFun_apply] using
    (hF.tendsto (toWeakSpace ℝ Q q)).comp hf

variable [CompleteSpace H]

/-- In a real Hilbert space, the Riesz representation theorem makes convergence of all
continuous linear functional evaluations equivalent to convergence of the inner products
with every fixed vector. -/
private lemma forallDualApplyTendsto_iff_forallInnerTendsto
    {ι : Type v} {l : Filter ι} {f : ι → H} {fStar : H} :
    (∀ ℓ : StrongDual ℝ H, Tendsto (fun i ↦ ℓ (f i)) l (𝓝 (ℓ fStar))) ↔
      ∀ g : H, Tendsto (fun i ↦ ⟪f i, g⟫_ℝ) l (𝓝 (⟪fStar, g⟫_ℝ)) := by
  constructor
  · intro h g
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm g] using
      h (InnerProductSpace.toDual ℝ H g)
  · intro h ℓ
    have hInner := h ((InnerProductSpace.toDual ℝ H).symm ℓ)
    have hEval :
        (fun n ↦ ⟪f n, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ) = fun n ↦ ℓ (f n) := by
      ext n
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hLimit : ⟪fStar, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ = ℓ fStar := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa only [hEval, hLimit] using hInner

/-- A sequence in a real Hilbert space converges weakly to `fStar` if and only if
`⟪f n, g⟫_ℝ` converges to `⟪fStar, g⟫_ℝ` for every `g : H`. -/
public theorem weakSeqTendsto_iff_forall_inner_tendsto {f : ℕ → H} {fStar : H} :
    weakSeqTendsto f fStar ↔
      ∀ g : H, Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 (⟪fStar, g⟫_ℝ)) :=
  weakSeqTendsto_iff_forall_dual_apply_tendsto.trans forallDualApplyTendsto_iff_forallInnerTendsto

section

variable {A : Type v} [Preorder A]

/-- A net in a complete real inner product space converges weakly to `x` if and only if
its scalar inner-product coordinates against every fixed vector converge to those of `x`. -/
public theorem weakConvergence_iff_forall_tendsto_inner_right (ξ : A → H) (x : H) :
    Tendsto (fun a ↦ toWeakSpace ℝ H (ξ a)) atTop (𝓝 (toWeakSpace ℝ H x)) ↔
      ∀ u : H, Tendsto (fun a ↦ ⟪ξ a, u⟫_ℝ) atTop (𝓝 ⟪x, u⟫_ℝ) := by
  refine Iff.trans ?_ (forallDualApplyTendsto_iff_forallInnerTendsto
    (l := atTop) (f := ξ) (fStar := x))
  have hInducing : Topology.IsInducing
      (fun (y : WeakSpace ℝ H) (ℓ : StrongDual ℝ H) ↦ (topDualPairing ℝ H).flip y ℓ) :=
    ⟨rfl⟩
  rw [hInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [Function.comp_apply, LinearMap.flip_apply, topDualPairing_apply,
    dual_apply_toWeakSpace]

omit [CompleteSpace H] in
/-- For a nonzero normal `u`, the distance from `ξ a` to the hyperplane through `x` with
normal `u` tends to zero exactly when `⟪ξ a, u⟫_ℝ` tends to `⟪x, u⟫_ℝ`. -/
private theorem tendsto_infDist_hyperplane_iff_tendsto_inner_right
    (ξ : A → H) (x u : H) (hu : u ≠ 0) :
    Tendsto (fun a ↦ Metric.infDist (ξ a) (innerProductLevelSet u ⟪x, u⟫_ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun a ↦ ⟪ξ a, u⟫_ℝ) atTop (𝓝 ⟪x, u⟫_ℝ) := by
  constructor
  · intro hdist
    have hdist' : Tendsto
        (fun a ↦ |⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ| / ‖u‖) atTop (𝓝 0) := by
      simpa [Metric.infDist_innerProductLevelSet, hu] using hdist
    have hnorm : Tendsto (fun a ↦ ‖⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ‖) atTop (𝓝 0) := by
      have hmul :=
        hdist'.mul (tendsto_const_nhds : Tendsto (fun _ : A ↦ ‖u‖) atTop (𝓝 ‖u‖))
      simpa [Real.norm_eq_abs, div_mul_cancel₀ _ (show ‖u‖ ≠ 0 by simpa using hu)] using hmul
    have hsub : Tendsto (fun a ↦ ⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero).2 hnorm
    simpa using
      hsub.add (tendsto_const_nhds : Tendsto (fun _ : A ↦ ⟪x, u⟫_ℝ) atTop (𝓝 ⟪x, u⟫_ℝ))
  · intro hξ
    have hsub : Tendsto (fun a ↦ ⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using
        hξ.add (tendsto_const_nhds : Tendsto (fun _ : A ↦ -⟪x, u⟫_ℝ) atTop (𝓝 (-⟪x, u⟫_ℝ)))
    have hnorm : Tendsto (fun a ↦ ‖⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ‖) atTop (𝓝 0) := by
      simpa using hsub.norm
    have hdist' : Tendsto
        (fun a ↦ ‖u‖⁻¹ * ‖⟪ξ a, u⟫_ℝ - ⟪x, u⟫_ℝ‖) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : A ↦ ‖u‖⁻¹) atTop (𝓝 ‖u‖⁻¹)).mul hnorm
    simpa [Metric.infDist_innerProductLevelSet, hu, Real.norm_eq_abs,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdist'

/-- A net in a complete real inner product space converges weakly to `x` if and only if
its distance to every closed hyperplane through `x` tends to zero. The hyperplanes are
represented by the level sets of the inner products with nonzero normals. -/
public theorem WeakSpace.tendsto_iff_forall_infDist_hyperplane
    (ξ : A → H) (x : H) :
    Tendsto (fun a ↦ toWeakSpace ℝ H (ξ a)) atTop (𝓝 (toWeakSpace ℝ H x)) ↔
      ∀ u : H, u ≠ 0 →
        Tendsto (fun a ↦ Metric.infDist (ξ a) (innerProductLevelSet u ⟪x, u⟫_ℝ)) atTop (𝓝 0) := by
  rw [weakConvergence_iff_forall_tendsto_inner_right]
  constructor
  · intro hξ u hu
    exact (tendsto_infDist_hyperplane_iff_tendsto_inner_right ξ x u hu).2 (hξ u)
  · intro hξ u
    by_cases hu : u = 0
    · simpa [hu] using (tendsto_const_nhds : Tendsto (fun _ : A ↦ (0 : ℝ)) atTop (𝓝 0))
    · exact (tendsto_infDist_hyperplane_iff_tendsto_inner_right ξ x u hu).1 (hξ u hu)

end

/-- An orthonormal sequence in a real Hilbert space converges weakly to zero. -/
public theorem Orthonormal.weakSeqTendsto_zero {f : ℕ → H} (hf : Orthonormal ℝ f) :
    weakSeqTendsto f 0 := by
  rw [weakSeqTendsto_iff_forall_inner_tendsto]
  intro g
  simpa only [inner_zero_left] using hf.tendsto_inner_right_zero g

/-- A sequence `x` in a real Hilbert space converges weakly to zero if there is an
orthonormal sequence `y` such that `‖x n - y n‖` tends to zero. -/
public theorem Orthonormal.weakSeqTendsto_zero_of_norm_sub_tendsto_zero
    (x y : ℕ → H) (hy : Orthonormal ℝ y)
    (hxy : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 (0 : ℝ))) :
    weakSeqTendsto x 0 :=
  weakSeqTendsto.of_norm_sub_tendsto_zero hy.weakSeqTendsto_zero hxy

/-- An orthonormal sequence in a real Hilbert space converges weakly to zero, while its
sequence of norms does not converge to zero. Thus the norm fails to be weakly sequentially
continuous at zero in the presence of such a sequence. -/
public theorem Orthonormal.weakSeqTendsto_zero_and_norm_not_tendsto_zero
    {f : ℕ → H} (hf : Orthonormal ℝ f) :
    weakSeqTendsto f 0 ∧ ¬ Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨Orthonormal.weakSeqTendsto_zero hf, ?_⟩
  intro hnorm
  exact Orthonormal.not_tendsto_zero hf (tendsto_zero_iff_norm_tendsto_zero.2 hnorm)

/-- A sequence `f : ℕ → H` in a real Hilbert space converges weakly to `fStar` if and only
if `⟪f n - fStar, g⟫_ℝ` converges to zero for every `g : H`. -/
public theorem WeakSpace.weakSeqTendsto_iff_forall_inner_sub_tendsto_zero
    {f : ℕ → H} {fStar : H} :
    weakSeqTendsto f fStar ↔
      ∀ g : H, Tendsto (fun n ↦ ⟪f n - fStar, g⟫_ℝ) atTop (𝓝 0) := by
  rw [weakSeqTendsto_iff_forall_inner_tendsto]
  constructor
  · intro h g
    simpa only [inner_sub_left] using (tendsto_sub_nhds_zero_iff.2 (h g))
  · intro h g
    exact tendsto_sub_nhds_zero_iff.1 (by simpa only [inner_sub_left] using h g)

/-- A weakly convergent sequence in a real Hilbert space has norm-bounded range. -/
public theorem WeakSpace.isBounded_range_of_tendsto
    {x : ℕ → H} {y : H}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H y))) :
    Bornology.IsBounded (Set.range x) := by
  have hInner := weakSeqTendsto_iff_forall_inner_tendsto.mp (weakSeqTendsto_iff.mpr hy)
  let T : ℕ → H →L[ℝ] ℝ := fun n ↦ InnerProductSpace.toDual ℝ H (x n)
  have hpointwise : ∀ u : H, ∃ C : ℝ, ∀ n : ℕ, ‖T n u‖ ≤ C := by
    intro u
    -- Weak convergence gives convergence of each scalar inner-product coordinate.
    have hu_bounded :
        Bornology.IsBounded (Set.range fun n ↦ inner ℝ (x n) u) :=
      Metric.isBounded_range_of_tendsto _ (hInner u)
    rcases isBounded_iff_forall_norm_le.mp hu_bounded with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro n
    have hCn : ‖inner ℝ (x n) u‖ ≤ C := hC _ (Set.mem_range_self n)
    simpa only [T, InnerProductSpace.toDual_apply_apply] using hCn
  -- Banach-Steinhaus upgrades the pointwise bounds to a uniform norm bound.
  obtain ⟨C, hC⟩ := ContinuousLinearMap.uniformBoundedness_real hpointwise
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro z ⟨n, rfl⟩
  have hTn : ‖T n‖ ≤ C := hC n
  change ‖InnerProductSpace.toDual ℝ H (x n)‖ ≤ C at hTn
  rw [(InnerProductSpace.toDual ℝ H).norm_map] at hTn
  exact hTn

/-- If `x` converges weakly to `x₀` and `u` converges in norm to `u₀` in a real
Hilbert space, then `⟪x n, u n⟫_ℝ` converges to `⟪x₀, u₀⟫_ℝ`. -/
public theorem weakSeqTendsto.tendsto_inner_of_tendsto
    {x u : ℕ → H} {x₀ u₀ : H}
    (hx : weakSeqTendsto x x₀) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ ⟪x n, u n⟫_ℝ) atTop (𝓝 ⟪x₀, u₀⟫_ℝ) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (WeakSpace.isBounded_range_of_tendsto (weakSeqTendsto_iff.mp hx))
  have hNorm := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hBound : Tendsto (fun n ↦ M * ‖u n - u₀‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hNorm.const_mul M
  have hError : Tendsto (fun n ↦ ⟪x n, u n - u₀⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hBound
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (Set.mem_range_self n)) (norm_nonneg _))
  have hFixed := weakSeqTendsto_iff_forall_inner_tendsto.mp hx u₀
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hError.add hFixed

/-- For a sequence converging weakly to zero and a finite family of test vectors, there is an
index beyond `N` where all the tested inner products have absolute value less than `δ`. -/
private lemma exists_far_index_with_small_inner_family (x : ℕ → H)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (0 : WeakSpace ℝ H)))
    {n : ℕ} (y : Fin (n + 1) → H) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > N, ∀ i, |inner ℝ (y i) (x m)| < δ := by
  have hx' : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop
      (nhds (toWeakSpace ℝ H (0 : H))) := by
    simpa only [map_zero] using hx
  have hall : ∀ᶠ m in atTop, ∀ i, |inner ℝ (y i) (x m)| < δ := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have hcoord : Tendsto (fun m ↦ inner ℝ (y i) (x m)) atTop (nhds 0) := by
      simpa only [real_inner_comm (y i), inner_zero_right] using
        (weakConvergence_iff_forall_tendsto_inner_right x (0 : H)).1 hx' (y i)
    have habs : Tendsto (fun m ↦ |inner ℝ (y i) (x m)|) atTop (nhds 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using hcoord.norm
    exact habs.eventually (eventually_lt_nhds hδ)
  rcases (hall.and (eventually_gt_atTop N)).exists with ⟨m, hm_small, hm_gt⟩
  exact ⟨m, hm_gt, hm_small⟩

omit [CompleteSpace H] in
/-- Normalizing a nonzero vector perturbs a unit vector by at most
twice the pre-normalization error. -/
-- Proof sketch: first compare `x` to the unnormalized vector `v`, then compare `v` to its
-- normalization using the reverse triangle inequality on the norms.
private lemma norm_sub_normalized_block_le_twice {x v : H} (hx : ‖x‖ = 1) (hv : v ≠ 0) :
    ‖x - (‖v‖)⁻¹ • v‖ ≤ 2 * ‖x - v‖ := by
  let y : H := (‖v‖)⁻¹ • v
  have hy_norm : ‖y‖ = 1 := by
    -- The normalization has unit norm because `v` is nonzero.
    calc
      ‖y‖ = |‖v‖⁻¹| * ‖v‖ := by
        simpa [y] using (norm_smul (‖v‖⁻¹) v)
      _ = 1 := by
        rw [abs_inv, abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hv_eq : v = ‖v‖ • y := by
    -- Recover `v` by scaling its normalization back by its norm.
    calc
      v = (‖v‖ * ‖v‖⁻¹) • v := by
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
      _ = ‖v‖ • y := by
        simp [y, smul_smul]
  have hcol : v - y = (‖v‖ - 1) • y := by
    -- The vector `v - y` stays on the same line as `y`.
    calc
      v - y = ‖v‖ • y - y := by
        simpa using congrArg (fun z => z - y) hv_eq
      _ = ‖v‖ • y - 1 • y := by rw [one_smul]
      _ = (‖v‖ - 1) • y := by
        simpa using (sub_smul ‖v‖ (1 : ℝ) y).symm
  have hvy : ‖v - y‖ = |‖v‖ - 1| := by
    -- Since `v` and `y` are positively collinear, their distance is the norm defect.
    calc
      ‖v - y‖ = ‖(‖v‖ - 1) • y‖ := by
        rw [hcol]
      _ = |‖v‖ - 1| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |‖v‖ - 1| := by simp [hy_norm]
  have hnorm_defect : |‖v‖ - 1| ≤ ‖x - v‖ := by
    -- The reverse triangle inequality controls the norm defect by the ambient distance.
    calc
      |‖v‖ - 1| ≤ ‖v - x‖ := by simpa [hx] using abs_norm_sub_norm_le v x
      _ = ‖x - v‖ := by rw [norm_sub_rev]
  calc
    ‖x - y‖ ≤ ‖x - v‖ + ‖v - y‖ := by
      -- Split the error into the truncation part and the normalization part.
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (x - v) (v - y))
    _ = ‖x - v‖ + |‖v‖ - 1| := by rw [hvy]
    _ ≤ ‖x - v‖ + ‖x - v‖ := by gcongr
    _ = 2 * ‖x - v‖ := by ring

/-- A strictly increasing extraction map on `Fin (n + 1)` and an orthonormal comparison
family whose termwise norm errors are bounded by `ε`. -/
private abbrev AlmostOrthonormalState (x : ℕ → H) (ε : ℕ → ℝ) (n : ℕ) :=
  { p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → H) //
    StrictMono p.1 ∧ Orthonormal ℝ p.2 ∧ ∀ i, ‖x (p.1 i) - p.2 i‖ ≤ ε i }

/-- The singleton stage at index zero uses the first unit vector `x 0` as its own comparison
vector, with zero approximation error for any nonnegative tolerance `ε 0`. -/
private def AlmostOrthonormalState.initial (x : ℕ → H) (ε : ℕ → ℝ)
    (hx₀ : ‖x 0‖ = 1) (hε₀ : 0 ≤ ε 0) : AlmostOrthonormalState x ε 0 := by
  refine ⟨((fun _ ↦ 0), (fun _ ↦ x 0)), ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim
  · -- The first stage consists of the singleton unit vector `x 0`.
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp [hx₀]
  · -- The singleton stage has zero approximation error.
    intro i
    fin_cases i
    simpa only [sub_self, norm_zero] using hε₀

omit [CompleteSpace H] in
/-- The finite linear combination built from the inner products
against an orthonormal family has norm controlled by the sum of the coefficient bounds. -/
-- Proof sketch: estimate the norm of the sum by the sum of the norms and then use the unit norm of
-- each orthonormal vector.
private lemma norm_sum_inner_smul_le {n : ℕ} {y : Fin (n + 1) → H} (hy : Orthonormal ℝ y) (z : H)
    {δ : ℝ} (hsmall : ∀ i, |inner ℝ (y i) z| ≤ δ) :
    ‖∑ i : Fin (n + 1), inner ℝ (y i) z • y i‖ ≤ (n + 1 : ℝ) * δ := by
  have hterm : ∀ i : Fin (n + 1), ‖inner ℝ (y i) z • y i‖ = |inner ℝ (y i) z| := by
    intro i
    rw [norm_smul, hy.norm_eq_one i, mul_one, Real.norm_eq_abs]
  calc
    ‖∑ i : Fin (n + 1), inner ℝ (y i) z • y i‖ ≤
        ∑ i : Fin (n + 1), ‖inner ℝ (y i) z • y i‖ := by
      exact norm_sum_le _ _
    _ = ∑ i : Fin (n + 1), |inner ℝ (y i) z| := by
      simp [hterm]
    _ ≤ ∑ i : Fin (n + 1), δ := by
      exact Finset.sum_le_sum fun i _ ↦ hsmall i
    _ = (n + 1 : ℝ) * δ := by
      simp [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [CompleteSpace H] in
/-- Subtracting the finite inner-product expansion makes the residual
orthogonal to each member of the orthonormal family. -/
-- Proof sketch: the orthonormal expansion reproduces the chosen coordinate, so the coordinate of
-- the residual vanishes after subtraction.
private lemma inner_residual_eq_zero {n : ℕ} {y : Fin (n + 1) → H} (hy : Orthonormal ℝ y) (z : H)
    (i : Fin (n + 1)) :
    inner ℝ (y i) (z - ∑ j : Fin (n + 1), inner ℝ (y j) z • y j) = 0 := by
  rw [inner_sub_right, hy.inner_right_fintype, sub_self]

omit [CompleteSpace H] in
/-- Adjoining the normalized residual of an orthonormal finite family
preserves orthonormality when the residual is orthogonal to the old family and nonzero. -/
-- Proof sketch: old-old pairs stay orthonormal, old-new and new-old pairs vanish by the residual
-- orthogonality, and the normalized residual has norm one.
private lemma orthonormal_snoc_normalized {n : ℕ} {y : Fin (n + 1) → H} (hy : Orthonormal ℝ y)
    {v : H}
    (hv : ∀ i, inner ℝ (y i) v = 0) (hv_ne : v ≠ 0) :
    Orthonormal ℝ (Fin.snoc y ((‖v‖)⁻¹ • v)) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last =>
        -- The new vector is normalized by the inverse of its norm.
        have hnorm : ‖(‖v‖)⁻¹ • v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
        simpa [Fin.snoc_last] using hnorm
    | cast i =>
        -- The old entries keep their unit norm.
        simpa using hy.norm_eq_one i
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last =>
            exact (hij rfl).elim
        | cast j =>
            -- The new vector is orthogonal to every old entry by assumption.
            have hv' : inner ℝ v (y j) = 0 := by
              simpa [real_inner_comm] using hv j
            simp [Fin.snoc_last, Fin.snoc_castSucc, hv', inner_smul_left]
    | cast i =>
        cases j using Fin.lastCases with
        | last =>
            -- The old vector is orthogonal to the new residual.
            simp [Fin.snoc_last, Fin.snoc_castSucc, hv i, inner_smul_right]
        | cast j =>
            -- Old-old pairs inherit orthogonality from the previous stage.
            have hneq : i ≠ j := by
              intro hij'
              apply hij
              simp [hij']
            simpa [Fin.snoc_castSucc] using hy.inner_eq_zero hneq

/-- A finite almost-orthonormal stage extends by choosing a later vector nearly orthogonal
to the old family and normalizing its residual. Both finite prefixes are preserved. -/
-- Proof sketch: choose a far index with uniformly small inner products against the old orthonormal
-- family, subtract the finite orthogonal expansion, normalize the residual, and append the new
-- data by `Fin.snoc`.
private lemma extend_almost_orthonormal_state (x : ℕ → H)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (0 : WeakSpace ℝ H)))
    (hx_norm : ∀ n : ℕ, ‖x n‖ = 1) {ε : ℕ → ℝ} {n : ℕ}
    (s : AlmostOrthonormalState x ε n) (hε_pos : 0 < ε (n + 1)) (hε_small : ε (n + 1) < 1 / 2) :
    ∃ s' : AlmostOrthonormalState x ε (n + 1),
      (∀ i : Fin (n + 1), s'.val.1 i.castSucc = s.val.1 i) ∧
      (∀ i : Fin (n + 1), s'.val.2 i.castSucc = s.val.2 i) := by
  let δ : ℝ := ε (n + 1) / (2 * (n + 1 : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  rcases exists_far_index_with_small_inner_family x hx s.val.2 (s.val.1 (Fin.last n)) hδ_pos with
    ⟨m, hm_gt, hm_small⟩
  let p : H := ∑ i : Fin (n + 1), inner ℝ (s.val.2 i) (x m) • s.val.2 i
  let v : H := x m - p
  let yNew : H := (‖v‖)⁻¹ • v
  have hp_norm_le : ‖p‖ ≤ (n + 1 : ℝ) * δ := by
    -- The old coordinates are all small, so the finite orthogonal expansion is small as well.
    exact norm_sum_inner_smul_le s.property.2.1 (x m) fun i ↦
      le_of_lt (hm_small i)
  have hp_half : ‖p‖ ≤ ε (n + 1) / 2 := by
    -- The chosen threshold makes the whole projection error at most `ε (n+1) / 2`.
    have hcard_pos : (0 : ℝ) < n + 1 := by positivity
    have hδ_mul : (n + 1 : ℝ) * δ = ε (n + 1) / 2 := by
      dsimp [δ]
      field_simp [hcard_pos.ne']
    calc
      ‖p‖ ≤ (n + 1 : ℝ) * δ := hp_norm_le
      _ = ε (n + 1) / 2 := hδ_mul
  have hxv : x m - v = p := by
    -- By construction, `v` is the residual after removing the finite orthogonal expansion.
    simp [v, p, sub_eq_add_neg, add_comm]
  have hv_dist : ‖x m - v‖ ≤ ε (n + 1) / 2 := by
    simpa [hxv] using hp_half
  have hv_ne : v ≠ 0 := by
    -- If the residual vanished, the unit vector `x m` would lie too close to `0`.
    intro hv_zero
    have hhalf_lt_one : ε (n + 1) / 2 < 1 := by
      nlinarith
    have : (1 : ℝ) ≤ ε (n + 1) / 2 := by
      calc
        (1 : ℝ) = ‖x m‖ := by simp [hx_norm m]
        _ = ‖x m - v‖ := by simp [hv_zero]
        _ ≤ ε (n + 1) / 2 := hv_dist
    linarith
  refine ⟨⟨(Fin.snoc s.val.1 m, Fin.snoc s.val.2 yNew), ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Appending a strictly later index preserves the strict monotonicity of the extraction map.
    intro i j hij
    cases j using Fin.lastCases with
    | last =>
        cases i using Fin.lastCases with
        | last =>
            exact (lt_irrefl _ hij).elim
        | cast i =>
            have hi_le : s.val.1 i ≤ s.val.1 (Fin.last n) := by
              by_cases hi_last : i = Fin.last n
              · simp [hi_last]
              · exact le_of_lt (s.property.1 (lt_of_le_of_ne (Fin.le_last i) hi_last))
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using lt_of_le_of_lt hi_le hm_gt
    | cast j =>
        cases i using Fin.lastCases with
        | last =>
            exact (not_lt_of_ge (Fin.le_last _)) hij |>.elim
        | cast i =>
            simpa [Fin.snoc_castSucc] using s.property.1 (Fin.castSucc_lt_castSucc_iff.1 hij)
  · -- The new comparison vector is the normalized residual, hence orthonormal to the old family.
    apply orthonormal_snoc_normalized s.property.2.1
    · intro i
      simpa [v, p] using inner_residual_eq_zero s.property.2.1 (x m) i
    · exact hv_ne
  · intro i
    cases i using Fin.lastCases with
    | last =>
        -- The last error estimate comes from the residual approximation and the normalization bound.
        have hnormalize :
            ‖x m - yNew‖ ≤ 2 * ‖x m - v‖ := by
          simpa [yNew] using
            norm_sub_normalized_block_le_twice (hx_norm m) hv_ne
        simpa [Fin.snoc_last] using
          (calc
            ‖x m - yNew‖ ≤ 2 * ‖x m - v‖ := hnormalize
            _ ≤ 2 * (ε (n + 1) / 2) := by gcongr
            _ = ε (n + 1) := by ring)
    | cast i =>
        -- The old error bounds are preserved on the old coordinates.
        simpa [Fin.snoc_castSucc] using s.property.2.2 i
  · intro i
    simp [Fin.snoc_castSucc]
  · intro i
    simp [Fin.snoc_castSucc]

/-- A weakly null sequence of unit vectors in a real Hilbert space admits a
subsequence that is asymptotic in norm to an orthonormal sequence. -/
-- Build compatible finite stages by removing the orthogonal expansion along the previous
-- comparison vectors and normalizing the residual.
public theorem WeakSpace.exists_subseq_orthonormal_of_tendsto_zero_of_norm_eq_one
    (x : ℕ → H)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (0 : WeakSpace ℝ H)))
    (hx_norm : ∀ n : ℕ, ‖x n‖ = 1) :
    ∃ subseq : ℕ → ℕ, ∃ orthonormalSeq : ℕ → H,
      StrictMono subseq ∧
        Orthonormal ℝ orthonormalSeq ∧
          Tendsto (fun n ↦ x (subseq n) - orthonormalSeq n) atTop (nhds (0 : H)) := by
  classical
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 4)⁻¹
  have hε_pos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hε_small : ∀ n, ε n < 1 / 2 := by
    intro n
    have hn : (0 : ℝ) ≤ n := by
      exact_mod_cast Nat.zero_le n
    have htwo : (2 : ℝ) < (n : ℝ) + 4 := by
      nlinarith
    simpa [ε] using one_div_lt_one_div_of_lt (show (0 : ℝ) < 2 by norm_num) htwo
  let states : ∀ n, AlmostOrthonormalState x ε n :=
    fun n ↦
      Nat.rec (AlmostOrthonormalState.initial x ε (hx_norm 0) (hε_pos 0).le)
        (fun n s ↦
          Classical.choose <|
            extend_almost_orthonormal_state x hx hx_norm s (hε_pos (n + 1))
              (hε_small (n + 1)))
        n
  have hstates_prefix :
      ∀ n,
        (∀ i : Fin (n + 1), (states (n + 1)).val.1 i.castSucc = (states n).val.1 i) ∧
        (∀ i : Fin (n + 1), (states (n + 1)).val.2 i.castSucc = (states n).val.2 i) := by
    intro n
    simpa [states] using
      (Classical.choose_spec <|
        extend_almost_orthonormal_state x hx hx_norm (states n) (hε_pos (n + 1))
          (hε_small (n + 1)))
  let subseq : ℕ → ℕ := fun n ↦ (states n).val.1 (Fin.last n)
  let orthSeq : ℕ → H := fun n ↦ (states n).val.2 (Fin.last n)
  have hstate_value :
      ∀ {m n : ℕ} (hmn : m ≤ n),
        (states n).val.2 ⟨m, Nat.lt_succ_of_le hmn⟩ = orthSeq m := by
    intro m n hmn
    induction n with
    | zero =>
        have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm
        simp [orthSeq]
    | succ n ihn =>
        by_cases hmn_eq : m = n + 1
        · subst hmn_eq
          have hlast :
              (⟨n + 1, Nat.lt_succ_of_le hmn⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
            ext
            rfl
          simp [orthSeq, hlast]
        · have hmn' : m ≤ n := by
            exact Nat.le_of_lt_succ (lt_of_le_of_ne hmn hmn_eq)
          have hpref := (hstates_prefix n).2
          calc
            (states (n + 1)).val.2 ⟨m, Nat.lt_succ_of_le hmn⟩
                = (states n).val.2 ⟨m, Nat.lt_succ_of_le hmn'⟩ := by
                    have hindex :
                        (⟨m, Nat.lt_succ_of_le hmn⟩ : Fin (n + 2)) =
                          (⟨m, Nat.lt_succ_of_le hmn'⟩ : Fin (n + 1)).castSucc := by
                      ext
                      rfl
                    rw [hindex]
                    exact hpref _
            _ = orthSeq m := ihn hmn'
  have hsubseq_strict : StrictMono subseq := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hlast :
        (states (n + 1)).val.1 (Fin.castSucc (Fin.last n)) < (states (n + 1)).val.1 (Fin.last (n + 1)) :=
      (states (n + 1)).property.1 (Fin.castSucc_lt_last (Fin.last n))
    simpa [subseq, (hstates_prefix n).1 (Fin.last n)] using hlast
  have horthSeq : Orthonormal ℝ orthSeq := by
    constructor
    · intro n
      simpa [orthSeq] using (states n).property.2.1.norm_eq_one (Fin.last n)
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
      · have hi_state :
            orthSeq i = (states j).val.2 ⟨i, Nat.lt_succ_of_lt hij_lt⟩ := by
          symm
          exact hstate_value (Nat.le_of_lt hij_lt)
        calc
          inner ℝ (orthSeq i) (orthSeq j)
              = inner ℝ ((states j).val.2 ⟨i, Nat.lt_succ_of_lt hij_lt⟩)
                  ((states j).val.2 (Fin.last j)) := by
                    simp [orthSeq, hi_state]
          _ = 0 := by
            apply (states j).property.2.1.inner_eq_zero
            exact Fin.ne_of_lt (show i < j from hij_lt)
      · have hj_state :
            orthSeq j = (states i).val.2 ⟨j, Nat.lt_succ_of_lt hij_gt⟩ := by
          symm
          exact hstate_value (Nat.le_of_lt hij_gt)
        calc
          inner ℝ (orthSeq i) (orthSeq j)
              = inner ℝ (orthSeq j) (orthSeq i) := by rw [real_inner_comm]
          _ = inner ℝ ((states i).val.2 ⟨j, Nat.lt_succ_of_lt hij_gt⟩)
                ((states i).val.2 (Fin.last i)) := by
                  simp [orthSeq, hj_state]
          _ = 0 := by
            apply (states i).property.2.1.inner_eq_zero
            exact Fin.ne_of_lt (show j < i from hij_gt)
  have hclose : ∀ n, ‖x (subseq n) - orthSeq n‖ ≤ ε n := by
    intro n
    simpa [subseq, orthSeq] using (states n).property.2.2 (Fin.last n)
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hshift
  refine ⟨subseq, orthSeq, hsubseq_strict, horthSeq, ?_⟩
  -- The stagewise error bounds are dominated by the explicit sequence `ε n → 0`.
  exact squeeze_zero_norm hclose hε_tendsto

end
