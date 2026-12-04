/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ReasLib.LinearAlgebra.Matrix.FinBlocks
public import ReasLib.LinearAlgebra.Matrix.IntegerUnimodular
public import ReasLib.NumberTheory.CoefficientGcd
public import ReasLib.NumberTheory.IntGCD

/-!
# Coefficient-gcd normal form for integer rows

Successive two-coordinate Bézout steps give a unimodular right multiplier
sending an integer row of positive length to its coefficient gcd followed by
zeros. A row with coefficient gcd one can therefore be completed to a
unimodular matrix as its first row.

An integer target occurs as the dot product with a given integer row exactly
when the row's coefficient gcd divides the target. For a nonzero row and a
divisible target, the normal form parametrizes the solutions by fixing the
first transformed coordinate to the quotient and leaving the others free.
-/

public section

open scoped BigOperators Matrix

variable {n : ℕ}

namespace ReasLib.CoefficientGcd

/-- The dot product of a coefficient-gcd normal-form row with `Fin.cons t z` is the
coefficient gcd times `t`. -/
theorem normalFormRow_dot_cons
    (a : Fin (n + 1) → ℤ)
    (t : ℤ)
    (z : Fin n → ℤ) :
    normalFormRow a ⬝ᵥ Fin.cons t z = coefficientGcd a * t := by
  -- In the normal form row, all tail entries are zero.
  rw [normalFormRow_eq_cons]
  simp [dotProduct, Fin.sum_univ_succ]

/-- An integer target is the dot product of `a` with an integer row exactly when it is
divisible by `coefficientGcd a`. -/
theorem exists_dotProduct_eq_iff_dvd
    (a : Fin n → ℤ)
    (c : ℤ) :
    (∃ x : Fin n → ℤ, a ⬝ᵥ x = c) ↔ coefficientGcd a ∣ c := by
  constructor
  · rintro ⟨x, rfl⟩
    -- Every summand is divisible by the coefficient gcd, so their sum is as well.
    refine Finset.dvd_sum ?_
    intro i hi
    exact dvd_mul_of_dvd_left (coefficientGcd_dvd a i) (x i)
  · rintro ⟨k, hk⟩
    rcases exists_sum_mul_eq_coefficientGcd a with ⟨u, hu⟩
    refine ⟨fun i ↦ k * u i, ?_⟩
    -- Scale a Bézout expression for `coefficientGcd a` by the quotient `k`.
    calc
      a ⬝ᵥ (fun i ↦ k * u i) = ∑ i : Fin n, k * (a i * u i) := by
        simp [dotProduct, mul_assoc, mul_left_comm, mul_comm]
      _ = k * ∑ i : Fin n, a i * u i := by
        rw [Finset.mul_sum]
      _ = k * coefficientGcd a := by rw [hu]
      _ = c := by simpa [mul_comm] using hk.symm

/-- A real target `c` is the cast of the dot product of `a` with an integer row exactly when
`c` is the cast of an integer divisible by `coefficientGcd a`. -/
theorem exists_realCast_dotProduct_eq_iff
    (a : Fin n → ℤ)
    (c : ℝ) :
    (∃ x : Fin n → ℤ, ((a ⬝ᵥ x : ℤ) : ℝ) = c) ↔
      ∃ z : ℤ, (z : ℝ) = c ∧ coefficientGcd a ∣ z := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a ⬝ᵥ x, hx, ?_⟩
    exact (exists_dotProduct_eq_iff_dvd a (a ⬝ᵥ x)).1 ⟨x, rfl⟩
  · rintro ⟨z, rfl, hz⟩
    rcases (exists_dotProduct_eq_iff_dvd a z).2 hz with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    exact_mod_cast hx

end ReasLib.CoefficientGcd

namespace Matrix

open ReasLib.CoefficientGcd

/-- With the tail of an integer row already in coefficient-gcd normal form, a two-coordinate
Bézout step extended by the identity reduces the full row to coefficient-gcd normal form.
The right multiplier has an integral two-sided inverse. -/
theorem exists_vecMul_cons_eq_gcdNormalForm_with_inverse
    (x : ℤ)
    (xs : Fin (n + 1) → ℤ) :
    ∃ R Rinv : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ,
      R * Rinv = 1 ∧
      Rinv * R = 1 ∧
      (Fin.cons x (normalFormRow xs)) ᵥ* R =
        normalFormRow (Fin.cons x xs) := by
  by_cases hzero : x = 0 ∧ coefficientGcd xs = 0
  · refine ⟨1, 1, by simp, by simp, ?_⟩
    -- When both active coordinates vanish, the identity matrix already gives the target normal
    -- form because the new coefficient gcd is zero.
    rw [normalFormRow_eq_cons, normalFormRow_eq_cons,
      coefficientGcd_cons, hzero.1, hzero.2]
    ext j
    cases j using Fin.cases with
    | zero =>
        simp
    | succ j =>
        cases j using Fin.cases with
        | zero =>
            simp
        | succ j =>
            simp
  · have hnot : x ≠ 0 ∨ coefficientGcd xs ≠ 0 := by
      by_cases hx : x = 0
      · right
        intro hg
        exact hzero ⟨hx, hg⟩
      · exact Or.inl hx
    rcases ReasLib.IntGCD.existsGLTwoVecMul_eq_gcd_zero x (coefficientGcd xs) hnot with ⟨U, hU⟩
    refine ⟨liftHeadMatrix (n := n) (U : Matrix (Fin 2) (Fin 2) ℤ),
      liftHeadMatrix (n := n) ((↑(U⁻¹)) : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_, ?_⟩
    · -- Extend the inverse coming from the `GL` witness by the identity on the tail.
      exact liftHeadMatrix_mul_eq_one (n := n) (by simp)
    · -- The other multiplication order is identical.
      exact liftHeadMatrix_mul_eq_one (n := n) (by simp)
    · -- First reduce the lifted action to the original `2 × 2` Bézout step, then identify the
      -- resulting first coordinate with the coefficient gcd of the longer row.
      calc
        (Fin.cons x (normalFormRow xs)) ᵥ*
            liftHeadMatrix (n := n) (U : Matrix (Fin 2) (Fin 2) ℤ) =
            Fin.cons (((![x, coefficientGcd xs] : Fin 2 → ℤ) ᵥ* (U : Matrix (Fin 2) (Fin 2) ℤ)) 0)
              (Fin.cons
                (((![x, coefficientGcd xs] : Fin 2 → ℤ) ᵥ* (U : Matrix (Fin 2) (Fin 2) ℤ)) 1)
                (fun _ : Fin n ↦ 0)) := by
              simpa [normalFormRow_eq_cons] using
                vecMul_liftHeadMatrix (n := n) x (coefficientGcd xs)
                  (U : Matrix (Fin 2) (Fin 2) ℤ)
        _ = Fin.cons ((Int.gcd x (coefficientGcd xs) : ℤ))
              (Fin.cons 0 (fun _ : Fin n ↦ 0)) := by
              simpa using
                congrArg
                  (fun w : Fin 2 → ℤ ↦
                    (Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin n ↦ 0)) : Fin (n + 2) → ℤ)) hU
        _ = normalFormRow (Fin.cons x xs) := by
              rw [normalFormRow_eq_cons, coefficientGcd_cons]
              ext j
              cases j using Fin.cases with
              | zero =>
                  simp
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      simp
                  | succ j =>
                      simp

/-- Every integer row can be sent to its coefficient-gcd normal form by right multiplication
by an integer matrix with an integral two-sided inverse. In dimension zero the row
and both matrices are empty. -/
theorem exists_vecMul_eq_gcdNormalForm_with_inverse
    (a : Fin n → ℤ) :
    ∃ T V : Matrix (Fin n) (Fin n) ℤ,
      T * V = 1 ∧
      V * T = 1 ∧
      a ᵥ* T = normalFormRow a := by
  induction n with
  | zero =>
      refine ⟨1, 1, by simp, by simp, ?_⟩
      -- On the empty index type, every row is definitionally zero.
      ext i
      exact Fin.elim0 i
  | succ m ih =>
      cases m with
      | zero =>
          let s : ℤ := if 0 ≤ a 0 then 1 else -1
          refine ⟨fun _ _ ↦ s, fun _ _ ↦ s, ?_, ?_, ?_⟩
          · -- In dimension `1`, the sign-correction scalar is its own inverse.
            ext i j
            fin_cases i
            fin_cases j
            by_cases hs : 0 ≤ a 0
            · simp [s, hs, Matrix.mul_apply, Fin.sum_univ_one]
            · simp [s, hs, Matrix.mul_apply, Fin.sum_univ_one]
          · -- The reverse multiplication order is identical in size `1`.
            ext i j
            fin_cases i
            fin_cases j
            by_cases hs : 0 ≤ a 0
            · simp [s, hs, Matrix.mul_apply, Fin.sum_univ_one]
            · simp [s, hs, Matrix.mul_apply, Fin.sum_univ_one]
          · -- Multiply by the sign correction to turn the unique entry into its normalization.
            ext j
            fin_cases j
            by_cases hs : 0 ≤ a 0
            · simp [s, hs, Matrix.vecMul, dotProduct, normalFormRow,
                coefficientGcd]
              simpa [Int.abs_eq_normalize] using (abs_of_nonneg hs).symm
            · have hneg : a 0 < 0 := lt_of_not_ge hs
              simp [s, hs, Matrix.vecMul, dotProduct, normalFormRow, coefficientGcd,
                mul_comm]
              simpa [Int.abs_eq_normalize] using (abs_of_neg hneg).symm
      | succ n =>
          refine Fin.consCases ?_ a
          intro x xs
          rcases ih xs with ⟨S, V, hSV, hVS, hSform⟩
          have hLiftForm :
              (Fin.cons x xs) ᵥ* liftTailMatrix S = Fin.cons x (normalFormRow xs) := by
            -- First separate the head and tail action, then plug in the inductive normal form.
            rw [vecMul_liftTailMatrix, hSform]
          rcases exists_vecMul_cons_eq_gcdNormalForm_with_inverse (n := n) x xs with
            ⟨R, Rinv, hRRinv, hRinvR, hRform⟩
          refine ⟨liftTailMatrix S * R, Rinv * liftTailMatrix V, ?_, ?_, ?_⟩
          · -- Compose the lifted tail inverse with the head-step inverse.
            calc
              (liftTailMatrix S * R) * (Rinv * liftTailMatrix V) =
                  liftTailMatrix S * (R * (Rinv * liftTailMatrix V)) := by
                    rw [Matrix.mul_assoc]
              _ = liftTailMatrix S * ((R * Rinv) * liftTailMatrix V) := by
                    simp [Matrix.mul_assoc]
              _ = liftTailMatrix S * (R * Rinv) * liftTailMatrix V := by
                    simp [Matrix.mul_assoc]
              _ = liftTailMatrix S * liftTailMatrix V := by rw [hRRinv, Matrix.mul_one]
              _ = 1 := liftTailMatrix_mul_eq_one hSV
          · -- The reverse multiplication order is analogous.
            calc
              (Rinv * liftTailMatrix V) * (liftTailMatrix S * R) =
                  Rinv * (liftTailMatrix V * (liftTailMatrix S * R)) := by
                    rw [Matrix.mul_assoc]
              _ = Rinv * ((liftTailMatrix V * liftTailMatrix S) * R) := by
                    simp [Matrix.mul_assoc]
              _ = Rinv * (liftTailMatrix V * liftTailMatrix S) * R := by
                    simp [Matrix.mul_assoc]
              _ = Rinv * R := by rw [liftTailMatrix_mul_eq_one hVS, Matrix.mul_one]
              _ = 1 := hRinvR
          · -- The main row action is the lifted tail normalizer followed by the Bézout head step.
            calc
              (Fin.cons x xs) ᵥ* (liftTailMatrix S * R) =
                  ((Fin.cons x xs) ᵥ* liftTailMatrix S) ᵥ* R := by
                    rw [Matrix.vecMul_vecMul]
              _ = (Fin.cons x (normalFormRow xs)) ᵥ* R := by rw [hLiftForm]
              _ = normalFormRow (Fin.cons x xs) := hRform

/-- Every integer row can be sent by a unimodular right multiplier to the row with its
coefficient gcd in the first position and zero in the remaining positions. In dimension
zero the normal form is the empty row. -/
theorem exists_isUnit_det_vecMul_eq_gcdNormalForm
    (a : Fin n → ℤ) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ,
      IsUnit T.det ∧
        a ᵥ* T = normalFormRow a := by
  rcases exists_vecMul_eq_gcdNormalForm_with_inverse a with ⟨T, V, hTV, hVT, hform⟩
  refine ⟨T, ?_, hform⟩
  -- Convert the explicit two-sided inverse into unimodularity.
  exact (Matrix.isUnit_det_iff_exists_int_inverse T).2 ⟨V, hTV, hVT⟩

/-- If right multiplication by `T` sends `a` to the first basis row, the first row
of any right inverse `V` of `T` is `a`. -/
private lemma row_eq_of_vecMul_eq_single_of_mul_eq_one
    (hn : 0 < n)
    (a : Fin n → ℤ)
    {T V : Matrix (Fin n) (Fin n) ℤ}
    (hTV : T * V = 1)
    (hform : a ᵥ* T = Pi.single ⟨0, hn⟩ 1) :
    V ⟨0, hn⟩ = a := by
  -- Right-multiplying the normalized row identity by `V` collapses `T * V` to the identity.
  have hvec : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) ᵥ* V = a := by
    calc
      (Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) ᵥ* V = (a ᵥ* T) ᵥ* V := by rw [hform]
      _ = a ᵥ* (T * V) := by rw [Matrix.vecMul_vecMul]
      _ = a := by simp [hTV]
  -- The basis row action is exactly evaluation at the first row.
  calc
    V ⟨0, hn⟩ = V.row ⟨0, hn⟩ := rfl
    _ = (Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) ᵥ* V := by
      symm
      exact Matrix.single_one_vecMul ⟨0, hn⟩ V
    _ = a := hvec

/-- In positive dimension, a primitive integer row `a` with coefficient gcd one is the first
row of a square integer matrix with unit determinant (either `1` or `-1`). -/
theorem exists_isUnit_det_first_row_eq_of_coefficientGcd_eq_one
    (hn : 0 < n)
    (a : Fin n → ℤ)
    (hgcd : coefficientGcd a = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ U ⟨0, hn⟩ = a := by
  rcases exists_vecMul_eq_gcdNormalForm_with_inverse a with ⟨T, V, hTV, hVT, hTform⟩
  -- Rewrite the normal form as the first basis row to match the matrix row API.
  have hsingle : a ᵥ* T = Pi.single ⟨0, hn⟩ 1 := by
    rw [hTform, normalFormRow_eq_single hn a, hgcd]
  -- The integral inverse is unimodular, and its first row recovers `a`.
  exact ⟨V, Matrix.isUnit_det_of_right_inverse hVT,
    row_eq_of_vecMul_eq_single_of_mul_eq_one hn a hTV hsingle⟩

/-- In positive dimension, a primitive integer row `a` with coefficient gcd one is the first
row of an element of `GL (Fin n) ℤ`. -/
theorem exists_GL_first_row_eq_of_coefficientGcd_eq_one
    (hn : 0 < n)
    (a : Fin n → ℤ)
    (hgcd : coefficientGcd a = 1) :
    ∃ U : GL (Fin n) ℤ, U ⟨0, hn⟩ = a := by
  rcases exists_isUnit_det_first_row_eq_of_coefficientGcd_eq_one hn a hgcd with ⟨U, hU, hrow⟩
  refine ⟨Matrix.GeneralLinearGroup.mk'' U hU, ?_⟩
  simpa using hrow

/-- For a nonzero integer row `a` and a unimodular right multiplier `T` taking it to
coefficient-gcd normal form, if `coefficientGcd a` divides `c`, the solutions to `a ⬝ᵥ x = c`
are exactly the images under `T` of the vectors with first coordinate `c / coefficientGcd a`. -/
theorem dotProduct_solutionSet_eq_range_cons
    (a : Fin (n + 1) → ℤ)
    (ha : a ≠ 0)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hT : IsUnit T.det)
    (hform : a ᵥ* T = normalFormRow a)
    (c : ℤ)
    (hc : coefficientGcd a ∣ c) :
    {x : Fin (n + 1) → ℤ | a ⬝ᵥ x = c} =
      Set.range (fun z : Fin n → ℤ ↦
        (T *ᵥ (Fin.cons (c / coefficientGcd a) z) : Fin (n + 1) → ℤ)) := by
  rcases (Matrix.isUnit_det_iff_exists_int_inverse T).1 hT with ⟨V, hTV, hVT⟩
  have hg_ne : coefficientGcd a ≠ 0 := coefficientGcd_ne_zero_of_nonzero a ha
  ext x
  constructor
  · intro hx
    let y : Fin (n + 1) → ℤ := V *ᵥ x
    have hxTy : x = T *ᵥ y := by
      -- Transport the solution through the integral inverse of `T`.
      calc
        x = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) *ᵥ x := by simp
        _ = (T * V) *ᵥ x := by rw [hTV]
        _ = T *ᵥ (V *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    have hyEq : normalFormRow a ⬝ᵥ y = c := by
      -- Rewrite the original equation through the normal-form row.
      calc
        normalFormRow a ⬝ᵥ y = (a ᵥ* T) ⬝ᵥ y := by rw [hform]
        _ = a ⬝ᵥ (T *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
        _ = a ⬝ᵥ x := by rw [hxTy]
        _ = c := hx
    have hyMul : coefficientGcd a * y 0 = c := by
      -- Evaluate the normal-form row on `y` by separating the first coordinate.
      calc
        coefficientGcd a * y 0 =
            normalFormRow a ⬝ᵥ Fin.cons (y 0) (Fin.tail y) := by
              symm
              simpa using normalFormRow_dot_cons a (y 0) (Fin.tail y)
        _ = normalFormRow a ⬝ᵥ y := by rw [Fin.cons_self_tail]
        _ = c := hyEq
    have hy0 : c / coefficientGcd a = y 0 := by
      -- Since `coefficientGcd a ≠ 0`, divide the recovered first-coordinate identity by it.
      exact Int.ediv_eq_of_eq_mul_left hg_ne (by simpa [mul_comm] using hyMul.symm)
    have hyCons : Fin.cons (c / coefficientGcd a) (Fin.tail y) = y := by
      rw [hy0, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ?_⟩
    calc
      T *ᵥ Fin.cons (c / coefficientGcd a) (Fin.tail y) = T *ᵥ y := by rw [hyCons]
      _ = x := hxTy.symm
  · rintro ⟨z, rfl⟩
    -- Every parametrized vector solves the equation because the normal-form row keeps only the
    -- first coordinate, and the divisibility hypothesis makes that coordinate integral.
    calc
      a ⬝ᵥ (T *ᵥ Fin.cons (c / coefficientGcd a) z) =
          (a ᵥ* T) ⬝ᵥ Fin.cons (c / coefficientGcd a) z := by
            rw [Matrix.dotProduct_mulVec]
      _ = normalFormRow a ⬝ᵥ Fin.cons (c / coefficientGcd a) z := by rw [hform]
      _ = coefficientGcd a * (c / coefficientGcd a) := normalFormRow_dot_cons a _ z
      _ = c := by simpa [mul_comm] using Int.ediv_mul_cancel hc

end Matrix

end
