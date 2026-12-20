/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Adjoint identities and norm estimates

The operator norm of a real Hilbert space operator `T` is the square root
of the norm of `T†T`, and `TT†` has the same range closure as `T`.
In the Hilbert direct sum, the orthogonal complement of the graph of `T`
consists of the pairs `(x, y)` satisfying `x + T† y = 0`.

A positive lower bound for an operator transfers to its adjoint on the
operator's range. A lower bound `c` for the adjoint also gives a preimage
of each `b` in the adjoint range with norm at most `‖b‖ / c`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 2, for the norm, range closure,
  and graph identities.
-/

public section

open scoped InnerProduct InnerProductSpace NNReal

universe u v w

namespace ContinuousLinearMap

section Real

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]


/-- In the Hilbert direct sum `H ⊕ K`, the orthogonal complement of the graph of `T`
is the kernel of the canonical graph map `fst + T† ∘ snd`. -/
theorem orthogonal_hilbertGraph (T : H →L[ℝ] K) :
    (T.toLinearMap.graph.map (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap)ᗮ =
      (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K).ker := by
  ext z
  constructor
  · intro hz
    change (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K) z = 0
    apply ext_inner_right ℝ
    intro x
    have hz' := (Submodule.mem_orthogonal' _ _).mp hz (WithLp.toLp 2 (x, T x))
    have hgraph : WithLp.toLp 2 (x, T x) ∈
        T.toLinearMap.graph.map (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap := by
      refine Submodule.mem_map.2 ?_
      exact ⟨(x, T x), by simp, rfl⟩
    simpa only [add_apply, comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, inner_add_left,
      T.adjoint_inner_left, inner_zero_left, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd] using hz' hgraph
  · intro hz
    change (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K) z = 0 at hz
    rw [Submodule.mem_orthogonal']
    intro w' hw'
    rcases Submodule.mem_map.1 hw' with ⟨w, hw, rfl⟩
    rw [LinearMap.mem_graph_iff] at hw
    rcases w with ⟨x, y⟩
    have hy : y = T x := by simpa using hw
    subst y
    change ⟪z, WithLp.toLp 2 (x, T x)⟫_ℝ = 0
    have hz0 := congrArg (fun v : H ↦ ⟪v, x⟫_ℝ) hz
    simpa only [add_apply, comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, inner_add_left,
      T.adjoint_inner_left, inner_zero_left, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd] using hz0

end Real

section RCLike

variable {𝕜 : Type w} {H : Type u} {K : Type v} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The operator norm is the square root of the norm of the Gram operator `T†T`. -/
theorem norm_eq_sqrt_norm_adjoint_comp_self (T : H →L[𝕜] K) :
    ‖T‖ = Real.sqrt ‖T† ∘L T‖ := by
  calc
    ‖T‖ = Real.sqrt (‖T‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt ‖T† ∘L T‖ := by rw [sq, T.norm_adjoint_comp_self]

/-- The closures of the ranges of `TT†` and `T` coincide. -/
theorem topologicalClosure_range_self_comp_adjoint (T : H →L[𝕜] K) :
    (T ∘L T†).range.topologicalClosure = T.range.topologicalClosure := by
  calc
    (T ∘L T†).range.topologicalClosure = ((T ∘L T†).rangeᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
    _ = ((T ∘L T†)†.ker)ᗮ := by rw [(T ∘L T†).orthogonal_range]
    _ = ((T ∘L T†).ker)ᗮ := by rw [adjoint_comp, adjoint_adjoint]
    _ = (T†.ker)ᗮ := by rw [T.ker_self_comp_adjoint]
    _ = T.range.topologicalClosure := by
      rw [T†.orthogonal_ker, adjoint_adjoint]
/-- A bounded operator has dense range exactly when its adjoint is injective. -/
theorem denseRange_iff_adjoint_injective (J : H →L[𝕜] K) :
    DenseRange J ↔ Function.Injective J.adjoint := by
  change Dense (J.range : Set K) ↔ _
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    orthogonal_range]
  exact LinearMap.ker_eq_bot

theorem denseRange_adjoint_iff (J : H →L[𝕜] K) :
    DenseRange J.adjoint ↔ Function.Injective J := by
  rw [denseRange_iff_adjoint_injective, adjoint_adjoint]

theorem denseRange_self_comp_adjoint_iff (J : H →L[𝕜] K) :
    DenseRange (J.comp J.adjoint) ↔ DenseRange J := by
  change Dense ((J.comp J.adjoint).range : Set K) ↔ Dense (J.range : Set K)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.dense_iff_topologicalClosure_eq_top,
    topologicalClosure_range_self_comp_adjoint]

theorem denseRange_adjoint_comp_self {J : H →L[𝕜] K} (hJ : Function.Injective J) :
    DenseRange (J.adjoint.comp J) := by
  simpa only [adjoint_adjoint] using
    J.adjoint.denseRange_self_comp_adjoint_iff.mpr (J.denseRange_adjoint_iff.mpr hJ)

/-- If `A` is bounded below by the positive modulus `γ`, its adjoint is bounded below by
the same modulus on the range of `A`. The estimate follows from Cauchy–Schwarz. -/
lemma mul_norm_le_norm_adjoint_of_mem_range
    (A : H →L[𝕜] K)
    {γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ : ∀ y : H, γ * ‖y‖ ≤ ‖A y‖) :
    ∀ ⦃w : K⦄, w ∈ A.range → γ * ‖w‖ ≤ ‖A.adjoint w‖ := by
  intro w hw
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hw
  by_cases hy0 : y = 0
  · simp [hy0]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  -- The lower norm bound provides the first factor needed for the Cauchy-Schwarz comparison.
  have hmul :
      γ * ‖y‖ * ‖A y‖ ≤ ‖A y‖ ^ (2 : ℕ) := by
    have hAy_pos : 0 < ‖A y‖ := (mul_pos hγ_pos hy_pos).trans_le (hγ y)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hγ y) hAy_pos.le
  -- The adjoint identity rewrites `‖A y‖²` into an inner product controlled by Cauchy-Schwarz.
  have hsq :
      ‖A y‖ ^ (2 : ℕ) ≤ ‖y‖ * ‖A.adjoint (A y)‖ := by
    calc
      ‖A y‖ ^ (2 : ℕ) = ‖inner 𝕜 (A y) (A y)‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      _ = ‖inner 𝕜 y (A.adjoint (A y))‖ := by rw [A.adjoint_inner_right]
      _ ≤ ‖y‖ * ‖A.adjoint (A y)‖ := norm_inner_le_norm _ _
  have hcompare :
      γ * ‖y‖ * ‖A y‖ ≤ ‖y‖ * ‖A.adjoint (A y)‖ :=
    hmul.trans hsq
  have hscaled :
      ‖y‖ * (γ * ‖A y‖) ≤ ‖y‖ * ‖A.adjoint (A y)‖ := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcompare
  exact le_of_mul_le_mul_left hscaled hy_pos

/-- If the adjoint of `A` is bounded below by a positive modulus `c`, every `b` has a
preimage in the adjoint range with norm at most `‖b‖ / c`. -/
theorem exists_preimage_norm_le_of_adjoint_lower_bound
    (A : H →L[𝕜] K) {c : ℝ} (hc : 0 < c) (hA : ∀ y : K, c * ‖y‖ ≤ ‖(A†) y‖)
    (b : K) : ∃ x : H, x ∈ (A†).range ∧ A x = b ∧ ‖x‖ ≤ ‖b‖ / c := by
  let gram : K →L[𝕜] K := A ∘L A†
  have hRange (y : K) : c * ‖(A†) y‖ ≤ ‖gram y‖ := by
    have hy : (A†) y ∈ (A†).range := ⟨y, rfl⟩
    simpa only [gram, comp_apply, adjoint_adjoint] using
      (A†).mul_norm_le_norm_adjoint_of_mem_range hc hA hy
  have hGram (y : K) : c ^ 2 * ‖y‖ ≤ ‖gram y‖ := by
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hA y) hc.le).trans (hRange y)
  have hcSq : 0 < c ^ 2 := pow_pos hc 2
  let inverseModulus : ℝ≥0 := ⟨(c ^ 2)⁻¹, inv_nonneg.mpr hcSq.le⟩
  have hAnti : AntilipschitzWith inverseModulus gram := by
    refine gram.antilipschitz_of_bound fun y ↦ ?_
    change ‖y‖ ≤ (c ^ 2)⁻¹ * ‖gram y‖
    rw [mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ hcSq).2 (by simpa only [mul_comm] using hGram y)
  have hKer : gram.ker = ⊥ := LinearMap.ker_eq_bot.mpr hAnti.injective
  have hAdjoint : gram† = gram := by simp only [gram, adjoint_comp, adjoint_adjoint]
  have hDense : gram.range.topologicalClosure = ⊤ := by
    rw [← hAdjoint, ← gram.orthogonal_ker, hKer, Submodule.bot_orthogonal_eq_top]
  have hBijective : Function.Bijective gram :=
    (gram.bijective_iff_dense_range_and_antilipschitz).2 ⟨hDense, inverseModulus, hAnti⟩
  obtain ⟨y, hy⟩ := hBijective.surjective b
  refine ⟨(A†) y, ⟨y, rfl⟩, hy, (le_div_iff₀ hc).2 ?_⟩
  simpa only [hy, mul_comm] using hRange y

end RCLike

section Real

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- If `A` is bounded below by the positive modulus `γ`, then `‖A.adjoint d‖` is at
least `γ` times the norm of the component of `d` orthogonal to the adjoint kernel. -/
lemma mul_norm_sub_starProjection_ker_adjoint_le
    (A : H →L[ℝ] K)
    {γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ : ∀ y : H, γ * ‖y‖ ≤ ‖A y‖) :
    ∀ d : K,
      γ * ‖d - ((A.adjoint.ker).starProjection d)‖ ≤ ‖A.adjoint d‖ := by
  let Kanti : ℝ≥0 := ⟨γ⁻¹, inv_nonneg.mpr hγ_pos.le⟩
  have hKanti : (Kanti : ℝ) = γ⁻¹ := rfl
  have hanti : AntilipschitzWith Kanti A := by
    refine ContinuousLinearMap.antilipschitz_of_bound A fun y ↦ ?_
    have hscaled : γ * ‖y‖ ≤ γ * ((Kanti : ℝ) * ‖A y‖) := by
      calc
        γ * ‖y‖ ≤ ‖A y‖ := hγ y
        _ = γ * ((Kanti : ℝ) * ‖A y‖) := by
          rw [hKanti, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
    exact le_of_mul_le_mul_left hscaled hγ_pos
  let N : Submodule ℝ K := A.adjoint.ker
  intro d
  let w : K := d - N.starProjection d
  have hw_orth : w ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal (K := N) d
  have horth_eq_range : Nᗮ = A.range := by
    -- The orthogonal complement of `ker A†` is the closed range of `A`.
    change A.adjoint.kerᗮ = A.range
    rw [A.adjoint.orthogonal_ker, adjoint_adjoint, closed_range_of_antilipschitz hanti]
  have hw_range : w ∈ A.range := by
    simpa [horth_eq_range] using hw_orth
  have hproj_zero : A.adjoint (N.starProjection d) = 0 := by
    exact LinearMap.mem_ker.mp (N.starProjection_apply_mem d)
  have hw_adjoint : A.adjoint w = A.adjoint d := by
    simp [w, hproj_zero]
  -- Once the orthogonal component is recognized as a range vector, the range-level lower bound
  -- transfers directly to `A† d`.
  have hw_bound :
      γ * ‖w‖ ≤ ‖A.adjoint w‖ :=
    mul_norm_le_norm_adjoint_of_mem_range A hγ_pos hγ hw_range
  rw [hw_adjoint] at hw_bound
  exact hw_bound

end Real

end ContinuousLinearMap
