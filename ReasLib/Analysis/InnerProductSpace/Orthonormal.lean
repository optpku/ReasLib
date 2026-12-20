/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Finite orthonormal expansions and orthonormal sequences

For a finite sum over a complex orthonormal family, the squared norm is the
sum of the squared moduli of its coefficients. For finite real orthonormal
families, an expansion of the squared approximation error yields Bessel's
inequality and identifies the unique minimizing coefficients as inner
products with the family.

Every infinite-dimensional real Hilbert space contains an orthonormal
sequence. Its inner products against each fixed vector tend to zero, and
distinct terms are a fixed positive distance apart, ruling out Cauchy
subsequences.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 2 and 3.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

@[expose] public section

namespace Orthonormal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

/-- The inner product of an orthonormal vector with a finite linear combination
vanishes when its index is outside the summation set. -/
theorem inner_right_sum_of_notMem (hv : Orthonormal ℂ v)
    (s : Finset ι) (c : ι → ℂ) {n : ι} (hn : n ∉ s) :
    inner ℂ (v n)
      (Finset.sum s (fun k => c k • v k)) = 0 := by
  classical
  have hOrthoIte := orthonormal_iff_ite.mp hv
  calc
    inner ℂ (v n)
        (Finset.sum s (fun k => c k • v k))
        = Finset.sum s
            (fun k => c k *
              inner ℂ (v n)
                (v k)) := by
          simp [inner_sum, inner_smul_right]
    _ = Finset.sum s (fun k => c k * (if n = k then (1 : ℂ) else 0)) := by
          simp [hOrthoIte]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          by_cases hnk : n = k
          · exfalso
            exact hn (hnk ▸ hk)
          · simp [hnk]

/-- The squared norm of a finite linear combination of a complex orthonormal family
equals the sum of the squared norms of its coefficients. -/
theorem norm_sq_sum (hv : Orthonormal ℂ v)
    (s : Finset ι) (c : ι → ℂ) :
    ‖Finset.sum s (fun k => c k • v k)‖ ^ (2 : ℕ) =
      Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
  let f := Finset.sum s (fun k => c k • v k)
  have hInner :
      inner ℂ f f = Finset.sum s (fun k => (starRingEnd ℂ) (c k) * c k) := by
    simpa [f] using hv.inner_sum c c s
  have hReal : ‖f‖ ^ (2 : ℕ) = Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
    calc
      ‖f‖ ^ (2 : ℕ) = Complex.re (inner ℂ f f) := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) f)
      _ = Complex.re (Finset.sum s (fun k => (starRingEnd ℂ) (c k) * c k)) := by
        rw [hInner]
      _ = Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
        simp [RCLike.conj_mul, pow_two]
  simpa [f] using hReal

section Cofinite

open scoped InnerProductSpace Topology

/-- An orthonormal family converges weakly to zero along the cofinite filter. -/
theorem tendsto_inner_right_zero_cofinite {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {f : ι → H} (hf : Orthonormal 𝕜 f) (g : H) :
    Filter.Tendsto (fun i ↦ inner 𝕜 (f i) g) Filter.cofinite (𝓝 0) := by
  have h := (hf.inner_products_summable g).tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

end Cofinite

section RealSequence

open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inner-product coefficients of a real orthonormal sequence against any fixed
vector tend to zero. -/
theorem tendsto_inner_right_zero {f : ℕ → H} (hf : Orthonormal ℝ f) (g : H) :
    Filter.Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) Filter.atTop (𝓝 0) := by
  simpa only [Nat.cofinite_eq_atTop] using hf.tendsto_inner_right_zero_cofinite g

/-- A real orthonormal sequence fails to converge to zero in norm because every term
has norm one. -/
theorem not_tendsto_zero {f : ℕ → H} (hf : Orthonormal ℝ f) :
    ¬ Filter.Tendsto f Filter.atTop (𝓝 0) := by
  intro h
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [hf.norm_eq_one] using (tendsto_zero_iff_norm_tendsto_zero.1 h)
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- A real orthonormal sequence has no Cauchy subsequence along a strictly increasing
index map, since distinct indices give terms at squared distance `2`. -/
theorem not_exists_cauchy_subseq {f : ℕ → H} (hf : Orthonormal ℝ f) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (f ∘ φ) := by
  rintro ⟨φ, hφ, hcauchy⟩
  -- A Cauchy subsequence eventually stays within distance one of a fixed term.
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hcauchy 1 zero_lt_one
  have hdist : ‖f (φ (N + 1)) - f (φ N)‖ < 1 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  -- Strict monotonicity gives orthogonal unit vectors at consecutive indices.
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  have hsq : ‖f (φ (N + 1)) - f (φ N)‖ ^ 2 = 2 := by
    norm_num [pow_two, norm_sub_sq_eq_norm_sq_add_norm_sq_real (hf.inner_eq_zero hne),
      hf.norm_eq_one]
  have hsq_lt : ‖f (φ (N + 1)) - f (φ N)‖ ^ 2 < 1 := by
    simpa using
      pow_lt_pow_left₀ hdist (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  linarith

end RealSequence

section RealFiniteFamily

open scoped BigOperators InnerProductSpace

variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared error from a linear combination of a finite real orthonormal family splits
into the orthogonal projection remainder and the sum of squared coefficient errors. -/
theorem norm_sub_sum_smul_sq
    (e : I → H) (he : Orthonormal ℝ e) (x : H) (α : I → ℝ) :
    ‖x - ∑ i : I, α i • e i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2 + ∑ i : I, |α i - ⟪x, e i⟫_ℝ| ^ 2 := by
  -- Expand the squared norm and evaluate the mixed and quadratic terms in coordinates.
  rw [norm_sub_sq_real]
  have h_inner : ⟪x, ∑ i : I, α i • e i⟫_ℝ = ∑ i : I, α i * ⟪x, e i⟫_ℝ := by
    simp only [_root_.inner_sum, inner_smul_right]
  have h_norm : ‖∑ i : I, α i • e i‖ ^ 2 = ∑ i : I, |α i| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sq_abs]
    simpa only [RCLike.conj_to_real, pow_two] using he.inner_sum α α Finset.univ
  rw [h_inner, h_norm]
  have h_expand :
      ∑ i : I, |α i - ⟪x, e i⟫_ℝ| ^ 2 =
        ∑ i : I, |α i| ^ 2 - 2 * ∑ i : I, α i * ⟪x, e i⟫_ℝ +
          ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2 := by
    -- Complete the square pointwise and sum the resulting identity.
    have h_pointwise (i : I) :
        |α i - ⟪x, e i⟫_ℝ| ^ 2 =
          |α i| ^ 2 - (2 * (α i * ⟪x, e i⟫_ℝ)) + |⟪x, e i⟫_ℝ| ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs, sub_sq]
      ring
    simp_rw [h_pointwise, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- The inner-product coefficients of a point in a finite real orthonormal family minimize
the squared distance from the point to a linear combination of that family. -/
theorem sum_inner_smul_sq_le (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    ∀ β : I → ℝ,
      ‖x - ∑ i : I, ⟪x, e i⟫_ℝ • e i‖ ^ 2 ≤ ‖x - ∑ i : I, β i • e i‖ ^ 2 := by
  intro β
  -- The completed-square identity leaves only a nonnegative coefficient error.
  rw [norm_sub_sum_smul_sq e he x (fun i ↦ ⟪x, e i⟫_ℝ), norm_sub_sum_smul_sq e he x β]
  have hnonneg : 0 ≤ ∑ i : I, |β i - ⟪x, e i⟫_ℝ| ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  simpa using le_add_of_nonneg_right
    (a := ‖x‖ ^ 2 - ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2) hnonneg

/-- For a finite real orthonormal family, attaining the minimal squared error forces every
coefficient to equal the corresponding inner-product coordinate of the point. -/
theorem eq_inner_of_sq_eq_minimum (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    ∀ β : I → ℝ,
      ‖x - ∑ i : I, β i • e i‖ ^ 2 = ‖x - ∑ i : I, ⟪x, e i⟫_ℝ • e i‖ ^ 2 →
        β = fun i ↦ ⟪x, e i⟫_ℝ := by
  intro β hβ
  rw [norm_sub_sum_smul_sq e he x β, norm_sub_sum_smul_sq e he x (fun i ↦ ⟪x, e i⟫_ℝ)] at hβ
  simp only [sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, add_zero] at hβ
  have hsum : ∑ i : I, |β i - ⟪x, e i⟫_ℝ| ^ 2 = 0 := by linarith
  -- The nonnegative sum of squares vanishes only if every coordinate error vanishes.
  funext i
  have hi : |β i - ⟪x, e i⟫_ℝ| ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg |β j - ⟪x, e j⟫_ℝ|)).1
      hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hi))

end RealFiniteFamily

end Orthonormal

/-- Every infinite-dimensional real Hilbert space contains an orthonormal sequence indexed
by `ℕ`. -/
theorem exists_orthonormal_sequence_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (h_infinite : ¬ FiniteDimensional ℝ H) :
    ∃ e : ℕ → H, Orthonormal ℝ e := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  -- A finite Hilbert-basis index set would force finite dimensionality.
  have hw_infinite : w.Infinite := by
    by_contra hw_infinite
    have hw_finite : w.Finite := (Set.finite_or_infinite w).resolve_right hw_infinite
    let indexFintype := hw_finite.fintype
    let orthonormalBasis := @HilbertBasis.toOrthonormalBasis ↥w ℝ _ H _ _ indexFintype b
    let basis := @OrthonormalBasis.toBasis ↥w ℝ _ H _ _ indexFintype orthonormalBasis
    exact h_infinite
      (@Module.Basis.finiteDimensional_of_finite ℝ H _ _ _ ↥w hw_finite basis)
  -- Extract a countable orthonormal subfamily from the infinite basis.
  let f : ℕ ↪ w := Set.Infinite.natEmbedding w hw_infinite
  exact ⟨fun n ↦ b (f n), b.orthonormal.comp f f.injective⟩

end
