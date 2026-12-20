/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import ReasLib.Analysis.Normed.Lp.Diagonal
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hilbert bases, separability and bounded multipliers

A subset of a real Hilbert space indexes a Hilbert basis via its inclusion
exactly when it is orthonormal and its algebraic span is dense.
A real Hilbert space is separable exactly when it admits such a basis indexed
by a countable subset. Bounded diagonal operators transfer between spaces
through any pair of Hilbert bases on the same index type.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

public section

open TopologicalSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inclusion of a subset of a real Hilbert space is the underlying family of a
Hilbert basis exactly when the inclusion is orthonormal and its real algebraic span is dense. -/
theorem HilbertBasis.exists_coe_eq_subtype_iff [CompleteSpace E] (C : Set E) :
    (∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E)) ↔
      Orthonormal ℝ ((↑) : C → E) ∧
        (Submodule.span ℝ C).topologicalClosure = ⊤ := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨hb ▸ b.orthonormal, ?_⟩
    simpa only [hb, Subtype.range_coe] using b.dense_span
  · rintro ⟨horth, hdense⟩
    have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range ((↑) : C → E))).topologicalClosure := by
      rw [Subtype.range_coe, hdense]
    exact ⟨HilbertBasis.mk horth hspan, HilbertBasis.coe_mk horth hspan⟩

/-- A real Hilbert space is separable exactly when it has a countable orthonormal basis,
expressed as a countable subset whose inclusion is the underlying family of a Hilbert basis. -/
theorem separableSpace_iff_exists_countable_hilbertBasis [CompleteSpace E] :
    SeparableSpace E ↔
      ∃ C : Set E, C.Countable ∧ ∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E) := by
  constructor
  · intro hsep
    obtain ⟨C, b, hb⟩ := exists_hilbertBasis ℝ E
    have horth : Orthonormal ℝ ((↑) : C → E) := hb ▸ b.orthonormal
    have hdisjoint : C.PairwiseDisjoint (fun x : E => Metric.ball x (1 / 2)) := by
      intro x hx y hy hxy
      have hxy' : (⟨x, hx⟩ : C) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
      have hdist : dist x y * dist x y = 1 * 1 + 1 * 1 := by
        rw [dist_eq_norm, norm_sub_sq_eq_norm_sq_add_norm_sq_real (horth.inner_eq_zero hxy'),
          horth.norm_eq_one ⟨x, hx⟩, horth.norm_eq_one ⟨y, hy⟩]
      apply Metric.ball_disjoint_ball
      by_contra! hlt
      have hmul := mul_nonneg (show 0 ≤ 1 - dist x y by linarith)
        (show 0 ≤ 1 + dist x y from add_nonneg zero_le_one dist_nonneg)
      nlinarith
    have hcount : C.Countable :=
      @Set.PairwiseDisjoint.countable_of_isOpen E _ hsep E _ _ hdisjoint
        (fun _ _ => Metric.isOpen_ball)
        (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
    exact ⟨C, hcount, b, hb⟩
  · rintro ⟨C, hC, b, hb⟩
    have hspan : (Submodule.span ℝ C).topologicalClosure = ⊤ := by
      simpa only [hb, Subtype.range_coe] using b.dense_span
    have hdense : Dense (Submodule.span ℝ C : Set E) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hspan, Submodule.top_coe]
    exact hdense.isSeparable_iff.mp (hC.isSeparable.span (R := ℝ))

namespace HilbertBasis

open Filter Topology
open scoped InnerProductSpace

section RCLike

variable {ι 𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] (b : HilbertBasis ι 𝕜 X)

/-- Transport the basis by a linear isometric equivalence. -/
@[expose] noncomputable def map (e : X ≃ₗᵢ[𝕜] Y) : HilbertBasis ι 𝕜 Y :=
  HilbertBasis.ofRepr (e.symm.trans b.repr)

@[simp] theorem map_apply (e : X ≃ₗᵢ[𝕜] Y) (i : ι) :
    b.map e i = e (b i) :=
  rfl

theorem ext_inner {x y : X} (h : ∀ i, ⟪b i, x⟫_𝕜 = ⟪b i, y⟫_𝕜) : x = y := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- Continuous linear maps agree if they agree on a Hilbert basis. -/
theorem ext_continuousLinearMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {f g : X →L[𝕜] Z} (h : ∀ i, f (b i) = g (b i)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  refine ((b.hasSum_repr x).mapL f).unique ?_
  refine ((b.hasSum_repr x).mapL g).congr_fun ?_
  intro i
  simp only [map_smul, h]

/-- Strong continuity of a uniformly bounded family of operators can be
checked on the members of a Hilbert basis. -/
theorem continuousOn_apply_of_basis {Z A : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [TopologicalSpace A] {s : Set A} (T : A → X →L[𝕜] Z) {K : ℝ}
    (hT : ∀ t ∈ s, ‖T t‖ ≤ K)
    (hc : ∀ i, ContinuousOn (fun t ↦ T t (b i)) s) (x : X) :
    ContinuousOn (fun t ↦ T t x) s := by
  let u : Finset ι → X := fun F ↦ ∑ i ∈ F, b.repr x i • b i
  have hu : Tendsto u atTop (𝓝 x) := b.hasSum_repr x
  have hlim : Tendsto (fun F ↦ K * ‖x - u F‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      ((tendsto_const_nhds (x := x)).sub hu).norm.const_mul K
  have hunif : TendstoUniformlyOn (fun F t ↦ T t (u F)) (fun t ↦ T t x) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with F hF t ht
    rw [dist_eq_norm, ← map_sub]
    exact ((T t).le_of_opNorm_le (hT t ht) _).trans_lt hF
  refine hunif.continuousOn (Eventually.frequently (Eventually.of_forall fun F ↦ ?_))
  simp only [u, map_sum, map_smul]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.smul (hc i)

variable (c : HilbertBasis ι 𝕜 Y) (m : ι → 𝕜) {K : ℝ}
  (hK : 0 ≤ K) (hm : ∀ i, ‖m i‖ ≤ K)

/-- Expand in the first basis, multiply each coefficient, and synthesize
in the second basis. No enumeration of the indices is required. -/
noncomputable def multiplier : X →L[𝕜] Y :=
  (↑c.repr.symm.toContinuousLinearEquiv : _ →L[𝕜] Y) ∘L
    (lp.diagonalCLM m hK hm ∘L (↑b.repr.toContinuousLinearEquiv : X →L[𝕜] _))

theorem repr_multiplier (x : X) (i : ι) :
    c.repr (b.multiplier c m hK hm x) i = m i * b.repr x i := by
  change c.repr (c.repr.symm (lp.diagonalCLM m hK hm (b.repr x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]

theorem multiplier_basis (i : ι) :
    b.multiplier c m hK hm (b i) = m i • c i := by
  classical
  apply c.repr.injective
  ext j
  rw [b.repr_multiplier c m hK hm, map_smul, b.repr_self, c.repr_self]
  by_cases h : j = i <;> simp [h]

theorem hasSum_multiplier (x : X) :
    HasSum (fun i ↦ m i • ⟪b i, x⟫_𝕜 • c i) (b.multiplier c m hK hm x) := by
  refine (c.hasSum_repr _).congr_fun ?_
  intro i
  rw [b.repr_multiplier c m hK hm, b.repr_apply_apply, mul_smul]

theorem norm_multiplier_le : ‖b.multiplier c m hK hm‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x ↦ ?_
  change ‖c.repr.symm (lp.diagonalCLM m hK hm (b.repr x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using
    (lp.diagonalCLM m hK hm).le_of_opNorm_le (lp.norm_diagonalCLM_le m hK hm) (b.repr x)

include hK hm in
/-- A uniform bound on a diagonal representation bounds the operator norm. -/
theorem opNorm_le_of_apply_basis {T : X →L[𝕜] Y} (hT : ∀ i, T (b i) = m i • c i) :
    ‖T‖ ≤ K := by
  rw [b.ext_continuousLinearMap (f := T) (g := b.multiplier c m hK hm)
    (fun i ↦ (hT i).trans (b.multiplier_basis c m hK hm i).symm)]
  exact b.norm_multiplier_le c m hK hm

/-- A finite partial sum of Hilbert coefficients has norm at most the original norm. -/
theorem norm_sum_repr_smul_le (F : Finset ι) (x : X) :
    ‖(∑ i ∈ F, b.repr x i • b i : X)‖ ≤ ‖x‖ := by
  classical
  let a : ι → 𝕜 := fun i ↦ if i ∈ F then 1 else 0
  have ha (i : ι) : ‖a i‖ ≤ 1 := by by_cases h : i ∈ F <;> simp [a, h]
  have hs := b.hasSum_multiplier b a zero_le_one ha x
  have he : (∑ i ∈ F, b.repr x i • b i) = b.multiplier b a zero_le_one ha x := by
    refine Eq.trans ?_ ((hasSum_sum_of_ne_finset_zero (s := F) ?_).unique hs)
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [a, hi, b.repr_apply_apply]
    · exact fun i hi ↦ by simp [a, hi]
  rw [he]
  simpa only [one_mul] using (b.multiplier b a zero_le_one ha).le_of_opNorm_le
    (b.norm_multiplier_le b a zero_le_one ha) x

end RCLike

/-- Parseval's identity for real Hilbert bases in the form of a convergent sum. -/
theorem hasSum_inner_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [sq, real_inner_comm x, real_inner_self_eq_norm_mul_norm] using
    b.hasSum_inner_mul_inner x x

variable {ι : Type*} [CompleteSpace E] (b : HilbertBasis ι ℝ E)
  (m : ι → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ i, ‖m i‖ ≤ K)

/-- Real spectral multipliers are self-adjoint. -/
theorem multiplier_isSelfAdjoint : IsSelfAdjoint (b.multiplier b m hK hm) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪b.multiplier b m hK hm x, y⟫_ℝ = ⟪x, b.multiplier b m hK hm y⟫_ℝ
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner x]
  refine tsum_congr fun i ↦ ?_
  have hc (z : E) : ⟪b i, b.multiplier b m hK hm z⟫_ℝ = m i * ⟪b i, z⟫_ℝ := by
    simpa only [b.repr_apply_apply] using b.repr_multiplier b m hK hm z i
  rw [real_inner_comm (b i) (b.multiplier b m hK hm x), real_inner_comm (b i) x,
    hc, hc, mul_assoc, mul_left_comm]

end HilbertBasis
