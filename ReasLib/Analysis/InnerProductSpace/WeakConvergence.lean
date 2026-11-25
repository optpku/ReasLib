module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import ReasLib.Analysis.InnerProductSpace.Orthonormal
public import ReasLib.Topology.Algebra.Module.WeakSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import ReasLib.Analysis.Normed.UniformBoundedness
import Mathlib.Analysis.Real.Sqrt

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
private lemma forallDualApplyTendsto_iff_forallInnerTendsto {f : ℕ → H} {fStar : H} :
    (∀ ℓ : StrongDual ℝ H, Tendsto (fun n ↦ ℓ (f n)) atTop (𝓝 (ℓ fStar))) ↔
      ∀ g : H, Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 (⟪fStar, g⟫_ℝ)) := by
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

/-- An orthonormal sequence in a real Hilbert space converges weakly to zero. -/
public theorem Orthonormal.weakSeqTendsto_zero {f : ℕ → H} (hf : Orthonormal ℝ f) :
    weakSeqTendsto f 0 := by
  rw [weakSeqTendsto_iff_forall_inner_tendsto]
  intro g
  simpa only [inner_zero_left] using hf.tendsto_inner_right_zero g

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

end
