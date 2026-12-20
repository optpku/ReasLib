/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Xuanzhi Ren, ReasBook, Yifan Bai
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.DoubleDual
public import ReasLib.Analysis.Normed.StrongDual
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.SeparationQuotient.Section

/-!
# Inner-product functionals and Riesz representation

The functional induced by a nonzero vector in a real inner product space
attains its norm at exactly one point of the closed unit ball, the
normalized vector. In a real Hilbert space every continuous linear
functional has a unique representing vector of the same norm. For a
complete positive semidefinite pairing, a representative exists by
passing through the separation quotient.

The module also identifies the Riesz map on the real line, evaluates
bidual functionals after pullback along the Riesz map, and computes the
pairing of a gradient with its normalized direction. It proves surjectivity
of the canonical continuous bidual map for real Hilbert spaces.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 4, 9, 10, and 13.
* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalization of a nonzero vector is a primal counterpart of its inner-product
functional. -/
lemma normalized_toDualMap_mem_primalCounterparts
    {a : E} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ∈ primalCounterparts (toDualMap ℝ E a) := by
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnorm_normalized : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have htoDual_norm : ‖toDualMap ℝ E a‖ = ‖a‖ := (toDualMap ℝ E).norm_map a
  -- Unfold the owner and verify the unit-ball and norm-attainment clauses separately.
  unfold primalCounterparts
  constructor
  · exact hnorm_normalized.le
  · calc
      (toDualMap ℝ E a) (‖a‖⁻¹ • a) = inner ℝ a (‖a‖⁻¹ • a) := by
        rw [InnerProductSpace.toDualMap_apply_apply]
      _ = ‖a‖⁻¹ * inner ℝ a a := by
        rw [real_inner_smul_right]
      _ = ‖a‖⁻¹ * ‖a‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
      _ = ‖a‖ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hnorma, one_mul]
      _ = ‖toDualMap ℝ E a‖ := by
        rw [htoDual_norm]

/-- Every primal counterpart of a nonzero vector’s inner-product functional has inner product
one with the normalized vector. -/
lemma normalized_inner_eq_one_of_mem_primalCounterparts
    {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)) :
    inner ℝ (‖a‖⁻¹ • a) x = 1 := by
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have happly : (toDualMap ℝ E a) x = ‖toDualMap ℝ E a‖ :=
    apply_eq_norm_of_mem_primalCounterparts hx
  have htoDual_norm : ‖toDualMap ℝ E a‖ = ‖a‖ := (toDualMap ℝ E).norm_map a
  have hinner_ax : inner ℝ a x = ‖a‖ := by
    -- Rewrite the owner equality into the ambient inner-product form.
    calc
      inner ℝ a x = (toDualMap ℝ E a) x := by
        rw [InnerProductSpace.toDualMap_apply_apply]
      _ = ‖toDualMap ℝ E a‖ := happly
      _ = ‖a‖ := htoDual_norm
  -- Normalize the attained pairing by scaling the first inner-product argument.
  calc
    inner ℝ (‖a‖⁻¹ • a) x = ‖a‖⁻¹ * inner ℝ a x := by
      rw [real_inner_smul_left]
    _ = ‖a‖⁻¹ * ‖a‖ := by
      rw [hinner_ax]
    _ = 1 := by
      rw [inv_mul_cancel₀ hnorma]

/-- Every primal counterpart of a nonzero vector’s inner-product functional equals the
normalized vector. -/
lemma eq_normalized_of_mem_primalCounterparts_toDualMap
    {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)) :
    x = ‖a‖⁻¹ • a := by
  have hnorm_normalized : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have hnorm_x : ‖x‖ = 1 := by
    have htoDual_ne : toDualMap ℝ E a ≠ 0 := by
      intro hzero
      apply ha
      exact (toDualMap ℝ E).injective (by simpa using hzero)
    exact norm_eq_one_of_mem_primalCounterparts htoDual_ne hx
  have hinner : inner ℝ (‖a‖⁻¹ • a) x = 1 :=
    normalized_inner_eq_one_of_mem_primalCounterparts ha hx
  -- Apply the equality case of Cauchy-Schwarz to the two unit vectors.
  have h_eq : ‖a‖⁻¹ • a = x :=
    (inner_eq_one_iff_of_norm_eq_one hnorm_normalized hnorm_x).mp hinner
  exact h_eq.symm

/-- The primal counterparts of a nonzero vector’s inner-product functional form the singleton
containing the normalized vector. -/
theorem primalCounterparts_toDualMap_eq_singleton_normalized
    {a : E} (ha : a ≠ 0) :
    primalCounterparts (toDualMap ℝ E a) = ({‖a‖⁻¹ • a} : Set E) := by
  ext x
  constructor
  · intro hx
    -- Every member equals the normalized vector.
    have hx_eq : x = ‖a‖⁻¹ • a :=
      eq_normalized_of_mem_primalCounterparts_toDualMap ha hx
    simpa [Set.mem_singleton_iff] using hx_eq
  · intro hx
    -- The normalized vector satisfies the defining primal-counterpart equalities.
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact normalized_toDualMap_mem_primalCounterparts ha


section
namespace ReasLib.Analysis.InnerProductSpace
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
open scoped Gradient
/-- Pairing a gradient with its normalized direction equals the gradient norm. -/
lemma inner_gradient_normalized_eq_norm
    {f : E → ℝ} {x : E} :
    inner ℝ (∇ f x) ((‖∇ f x‖)⁻¹ • ∇ f x) = ‖∇ f x‖ := by
  by_cases h : ∇ f x = 0
  · simp [h]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
end ReasLib.Analysis.InnerProductSpace

end

/-- On the real line, the scalar coordinate functional equals the underlying algebraic
functional of the inner-product dual map. -/
lemma toSpanSingletonReal_eq_toDualMap (y : ℝ) :
    LinearMap.toSpanSingleton ℝ ℝ y = (InnerProductSpace.toDualMap ℝ ℝ y : Module.Dual ℝ ℝ) := by
  -- A linear functional on `ℝ` is determined by its value at `1`.
  apply LinearMap.ext_ring
  calc
    LinearMap.toSpanSingleton ℝ ℝ y 1 = y := by simp
    _ = inner ℝ y (1 : ℝ) := by
          calc
            y = y * 1 := by ring
            _ = y * inner ℝ (1 : ℝ) (1 : ℝ) := by simp
            _ = inner ℝ (y • (1 : ℝ)) (1 : ℝ) := by rw [real_inner_smul_left]
            _ = inner ℝ y (1 : ℝ) := by simp
    _ = InnerProductSpace.toDualMap ℝ ℝ y 1 := by
          rw [InnerProductSpace.toDualMap_apply_apply]

namespace ReasLib.Analysis.InnerProductSpace

open scoped _root_.InnerProductSpace

/-- Every continuous real-linear functional `f` on a real Hilbert space has a unique
representing vector `u` with `f x = ⟪x, u⟫_ℝ` for every `x` and with the same norm as `f`. -/
theorem existsUnique_riesz_representation
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H →L[ℝ] ℝ) :
    ∃! u : H, (∀ x : H, f x = ⟪x, u⟫_ℝ) ∧ ‖f‖ = ‖u‖ := by
  -- The inverse Riesz isometry gives the representative. Its injectivity gives uniqueness.
  refine ⟨(_root_.InnerProductSpace.toDual ℝ H).symm f, ?_, ?_⟩
  · constructor
    · intro x
      have hu_apply :
          _root_.InnerProductSpace.toDual ℝ H ((_root_.InnerProductSpace.toDual ℝ H).symm f) x =
            f x := by
        exact DFunLike.congr_fun ((_root_.InnerProductSpace.toDual ℝ H).apply_symm_apply f) x
      calc
        f x = _root_.InnerProductSpace.toDual ℝ H
            ((_root_.InnerProductSpace.toDual ℝ H).symm f) x := hu_apply.symm
        _ = ⟪x, (_root_.InnerProductSpace.toDual ℝ H).symm f⟫_ℝ := by
          rw [_root_.InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · exact (((_root_.InnerProductSpace.toDual ℝ H).symm).norm_map f).symm
  · intro v hv
    have hv_toDual : _root_.InnerProductSpace.toDual ℝ H v = f := by
      ext x
      simpa [_root_.InnerProductSpace.toDual_apply_apply, real_inner_comm] using (hv.1 x).symm
    exact (_root_.InnerProductSpace.toDual ℝ H).injective <|
      hv_toDual.trans ((_root_.InnerProductSpace.toDual ℝ H).apply_symm_apply f).symm

/-- Every continuous real-linear functional `F` on a real Hilbert space has a unique vector
`f` such that `F x = inner ℝ x f` for every `x`. This vector is the inverse image of `F`
under the Fréchet–Riesz equivalence. -/
theorem existsUnique_inner_right_eq
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : V →L[ℝ] ℝ) :
    ∃! f : V, ∀ x : V, F x = inner ℝ x f := by
  obtain ⟨f, hf, _⟩ := existsUnique_riesz_representation F
  refine ⟨f, hf.1, ?_⟩
  intro g hg
  exact _root_.ext_inner_left ℝ fun x ↦ (hg x).symm.trans (hf.1 x)

open SeparationQuotient in
/-- Every continuous real-linear functional `F` on a complete real semi-inner-product space
has a representing vector `f` in that space with `F x = c.inner x f` for every `x`, where `c`
is the positive semidefinite core. Continuity and completeness use the seminorm induced by `c`. -/
theorem exists_inner_right_eq
    {V : Type u} [AddCommGroup V] [Module ℝ V] [c : PreInnerProductSpace.Core ℝ V] :
    -- Local instance justification (defeq pin): Completeness and continuity use the seminorm induced by c.
    letI : SeminormedAddCommGroup V := _root_.InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
    ∀ [CompleteSpace V] (F : V →L[ℝ] ℝ), ∃ f : V, ∀ x : V, F x = c.inner x f :=
  -- Local instance justification (defeq pin): The quotient uses the same core-induced topology as F.
  letI : SeminormedAddCommGroup V := _root_.InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  fun F => by
    -- Local instance justification (defeq pin): The quotient pairing descends the pairing of c.
    letI : InnerProductSpace ℝ V := _root_.InnerProductSpace.ofCore c
    let Fq : SeparationQuotient V →L[ℝ] ℝ :=
      liftCLM F fun x y hxy ↦ (hxy.map <| map_continuous F).eq
    obtain ⟨f, hf, -⟩ := existsUnique_inner_right_eq Fq
    refine ⟨outCLM ℝ V f, ?_⟩
    intro x
    calc
      F x = Fq (mk x) := by simp [Fq]
      _ = inner ℝ (mk x) f := hf (mk x)
      _ = inner ℝ (mk x) (mk (outCLM ℝ V f)) := by rw [mk_outCLM]
      _ = c.inner x (outCLM ℝ V f) := inner_mk_mk x (outCLM ℝ V f)

end ReasLib.Analysis.InnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pulling algebraic bidual evaluation at `x` back along the real Riesz map gives
the Riesz functional of `x`. -/
lemma InnerProductSpace.dualMap_riesz_eval_eq_riesz (x : E) :
    (((ContinuousLinearMap.coeLM ℝ).comp
        (InnerProductSpace.toDual ℝ E).toLinearEquiv.toLinearMap).dualMap
        (Module.Dual.eval ℝ E x)) =
      (toDualMap ℝ E x : Module.Dual ℝ E) := by
  ext u
  change ((InnerProductSpace.toDual ℝ E u : StrongDual ℝ E) : Module.Dual ℝ E) x =
      (toDualMap ℝ E x : Module.Dual ℝ E) u
  change inner ℝ u x = inner ℝ x u
  rw [real_inner_comm]

end

namespace InnerProductSpace

/-- Every element of the continuous bidual of a real Hilbert space is evaluation at a vector.
The result follows by applying Riesz representation twice and requires no finite-dimensional
hypothesis. -/
theorem surjective_inclusionInDoubleDual
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let J := InnerProductSpace.toDual ℝ E
  let ψ : StrongDual ℝ E := Φ.comp J.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨J.symm ψ, ?_⟩
  ext g
  obtain ⟨x, rfl⟩ := J.surjective g
  change J x (J.symm ψ) = Φ (J x)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

/-- The canonical map from a real Hilbert space with the weak topology into its weak-star
bidual has closed range because its range is the entire bidual. -/
theorem isClosed_range_inclusionInDoubleDualWeak
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E)) := by
  have hsurj := (NormedSpace.surjective_inclusionInDoubleDualWeak_iff ℝ E).mpr
    (surjective_inclusionInDoubleDual E)
  rw [Set.range_eq_univ.mpr hsurj]
  exact isClosed_univ

end InnerProductSpace
