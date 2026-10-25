/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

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

end Orthonormal

end
