module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators

public section

open scoped BigOperators ComplexConjugate ComplexOrder

namespace Matrix

/-- If subtracting a real scalar multiple of the identity leaves a positive semidefinite matrix,
the real part of its original quadratic evaluation bounds that scalar times the sum of the
vector's squared coordinate norms. -/
theorem re_dotProduct_mulVec_ge_of_posSemidef_sub_smul_one {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {a : ℝ}
    (hM : (M - (a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) (x : n → ℂ) :
    a * (∑ i, Complex.normSq (x i)) ≤ (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1
  have hnorm : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_sum]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hnorm,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re] at h
  exact sub_nonneg.mp h

end Matrix
