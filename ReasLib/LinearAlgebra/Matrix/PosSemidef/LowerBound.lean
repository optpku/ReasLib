module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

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

/-- If subtracting `a` times the identity leaves a complex matrix positive
semidefinite, then subtracting `b` times the identity also does so for any
real `b ≤ a`. -/
theorem PosSemidef.sub_real_smul_one_of_le {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} {a b : ℝ}
    (hA : (A - (a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hab : b ≤ a) :
    (A - (b : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hI := (Matrix.PosSemidef.one (n := n) (R := ℂ)).smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr hab))
  convert! hA.add hI using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Complex.ofReal_sub]
  ring

end Matrix
