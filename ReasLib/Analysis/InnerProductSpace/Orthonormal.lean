/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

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

section RealSequence

open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inner-product coefficients of a real orthonormal sequence against any fixed
vector tend to zero. -/
theorem tendsto_inner_right_zero {f : ℕ → H} (hf : Orthonormal ℝ f) (g : H) :
    Filter.Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun n ↦ ‖⟪f n, g⟫_ℝ‖ ^ 2) Filter.atTop (𝓝 0) :=
    (hf.inner_products_summable g).tendsto_atTop_zero
  have hnorm : Filter.Tendsto (fun n ↦ ‖⟪f n, g⟫_ℝ‖) Filter.atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- A real orthonormal sequence fails to converge to zero in norm because every term
has norm one. -/
theorem not_tendsto_zero {f : ℕ → H} (hf : Orthonormal ℝ f) :
    ¬ Filter.Tendsto f Filter.atTop (𝓝 0) := by
  intro h
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [hf.norm_eq_one] using (tendsto_zero_iff_norm_tendsto_zero.1 h)
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

end RealSequence

end Orthonormal

end
