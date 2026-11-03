/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.VectorClutchingBasics

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the polynomial column transvection used to compare
vector-clutching modules after right multiplication of the clutching matrix. -/
def equalEndpointVectorClutchingTransvectionRightVector {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    n → equalEndpointPolynomialMulModule k :=
  fun i =>
    if i = t.i then
      let p : Polynomial k := Polynomial.C t.c * (Polynomial.X - Polynomial.C (1 : k))
      ((equalEndpointPolynomialMulModule.toPolynomial k (x i) +
          p * equalEndpointPolynomialMulModule.toPolynomial k (x t.j) : Polynomial k) :
        equalEndpointPolynomialMulModule k)
    else x i

/-- Helper for Chap10 Example 10 55 5: the right transvection path is the identity at endpoint
`1`. -/
theorem equalEndpointVectorClutchingTransvectionRightVector_eval_one
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) (i : n) :
    Polynomial.eval 1
        (equalEndpointPolynomialMulModule.toPolynomial k
          (equalEndpointVectorClutchingTransvectionRightVector k t x i)) =
      Polynomial.eval 1 (equalEndpointPolynomialMulModule.toPolynomial k (x i)) := by
  -- At `X = 1`, the coefficient `c (X - 1)` vanishes, so every coordinate is unchanged.
  by_cases h : i = t.i
  · subst i
    simp [equalEndpointVectorClutchingTransvectionRightVector,
      equalEndpointPolynomialMulModule.toPolynomial]
  · simp [equalEndpointVectorClutchingTransvectionRightVector,
      equalEndpointPolynomialMulModule.toPolynomial, h]

/-- Helper for Chap10 Example 10 55 5: at endpoint `0`, the right transvection path applies the
inverse elementary column operation in the transvection target coordinate. -/
theorem equalEndpointVectorClutchingTransvectionRightVector_eval_zero_same
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    Polynomial.eval 0
        (equalEndpointPolynomialMulModule.toPolynomial k
          (equalEndpointVectorClutchingTransvectionRightVector k t x t.i)) =
      Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x t.i)) +
        (-t.c) * Polynomial.eval 0
          (equalEndpointPolynomialMulModule.toPolynomial k (x t.j)) := by
  -- At `X = 0`, the coefficient `c (X - 1)` evaluates to `-c`.
  simp [equalEndpointVectorClutchingTransvectionRightVector,
    equalEndpointPolynomialMulModule.toPolynomial]

/-- Helper for Chap10 Example 10 55 5: the right transvection path fixes every coordinate other
than the transvection target coordinate at endpoint `0`. -/
theorem equalEndpointVectorClutchingTransvectionRightVector_eval_zero_of_ne
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) {i : n} (hi : i ≠ t.i) :
    Polynomial.eval 0
        (equalEndpointPolynomialMulModule.toPolynomial k
          (equalEndpointVectorClutchingTransvectionRightVector k t x i)) =
      Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x i)) := by
  -- Away from the target coordinate, the polynomial transvection vector is definitionally the
  -- original vector.
  simp [equalEndpointVectorClutchingTransvectionRightVector,
    equalEndpointPolynomialMulModule.toPolynomial, hi]

/-- Helper for Chap10 Example 10 55 5: a vector whose endpoint-`0` values are transformed by the
inverse of a transvection pairs with `g * t` exactly as the original vector pairs with `g`. -/
theorem equalEndpointVectorClutchingTransvectionRight_endpoint_sum
    {n : Type u} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) (t : Matrix.TransvectionStruct n k) (v y : n → k)
    (hy_i : y t.i = v t.i + (-t.c) * v t.j)
    (hy_ne : ∀ {b : n}, b ≠ t.i → y b = v b) (a : n) :
    ∑ b : n, (g * t.toMatrix) a b * y b = ∑ b : n, g a b * v b := by
  -- Split the row sum first at the changed column of `g * t`, then at the changed coordinate of
  -- the endpoint vector; the two correction terms cancel.
  have hy_j : y t.j = v t.j := hy_ne t.hij.symm
  have hi_mem : t.i ∈ Finset.univ.erase t.j := by
    simp [t.hij]
  have htarget :
      ∑ b : n, g a b * v b =
        g a t.j * v t.j +
          (g a t.i * v t.i +
            (((Finset.univ.erase t.j).erase t.i).sum (fun b => g a b * v b))) := by
    rw [← Finset.add_sum_erase Finset.univ (fun b => g a b * v b)
      (Finset.mem_univ t.j)]
    rw [← Finset.add_sum_erase (Finset.univ.erase t.j) (fun b => g a b * v b)
      hi_mem]
  calc
    ∑ b : n, (g * t.toMatrix) a b * y b =
        (g * t.toMatrix) a t.j * y t.j +
          (Finset.univ.erase t.j).sum (fun b => (g * t.toMatrix) a b * y b) := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun b => (g * t.toMatrix) a b * y b) (Finset.mem_univ t.j)]
    _ = (g a t.j + t.c * g a t.i) * v t.j +
          (Finset.univ.erase t.j).sum (fun b => g a b * y b) := by
          rw [Matrix.TransvectionStruct.toMatrix, Matrix.mul_transvection_apply_same, hy_j]
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          have hbne : b ≠ t.j := (Finset.mem_erase.mp hb).1
          rw [Matrix.mul_transvection_apply_of_ne (i := t.i) (j := t.j) a b hbne t.c g]
    _ = (g a t.j + t.c * g a t.i) * v t.j +
          (g a t.i * (v t.i + (-t.c) * v t.j) +
            (((Finset.univ.erase t.j).erase t.i).sum (fun b => g a b * v b))) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase t.j)
            (fun b => g a b * y b) hi_mem]
          rw [hy_i]
          congr 2
          apply Finset.sum_congr rfl
          intro b hb
          have hbne : b ≠ t.i := (Finset.mem_erase.mp hb).1
          rw [hy_ne hbne]
    _ = g a t.j * v t.j +
          (g a t.i * v t.i +
            (((Finset.univ.erase t.j).erase t.i).sum (fun b => g a b * v b))) := by
          ring
    _ = ∑ b : n, g a b * v b := htarget.symm

/-- Helper for Chap10 Example 10 55 5: the polynomial right-transvection path sends
`g`-clutching vectors to `(g * t)`-clutching vectors. -/
theorem equalEndpointVectorClutchingCondition_transvection_right
    {n : Type u} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) (t : Matrix.TransvectionStruct n k)
    {x : n → equalEndpointPolynomialMulModule k}
    (hx : equalEndpointVectorClutchingCondition (k := k) g x) :
    equalEndpointVectorClutchingCondition (k := k) (g * t.toMatrix)
      (equalEndpointVectorClutchingTransvectionRightVector k t x) := by
  -- Endpoint `1` is unchanged, while endpoint `0` is acted on by the inverse elementary column
  -- operation, so the row sum for `g * t` collapses to the original `g`-clutching equation.
  intro a
  have hone :
      Polynomial.eval 1
          (equalEndpointPolynomialMulModule.toPolynomial k
            (equalEndpointVectorClutchingTransvectionRightVector k t x a)) =
        Polynomial.eval 1 (equalEndpointPolynomialMulModule.toPolynomial k (x a)) :=
    equalEndpointVectorClutchingTransvectionRightVector_eval_one (k := k) t x a
  have hzero_i :
      Polynomial.eval 0
          (equalEndpointPolynomialMulModule.toPolynomial k
            (equalEndpointVectorClutchingTransvectionRightVector k t x t.i)) =
        Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x t.i)) +
          (-t.c) * Polynomial.eval 0
            (equalEndpointPolynomialMulModule.toPolynomial k (x t.j)) :=
    equalEndpointVectorClutchingTransvectionRightVector_eval_zero_same (k := k) t x
  have hzero_ne :
      ∀ {b : n}, b ≠ t.i →
        Polynomial.eval 0
            (equalEndpointPolynomialMulModule.toPolynomial k
              (equalEndpointVectorClutchingTransvectionRightVector k t x b)) =
          Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x b)) := by
    intro b hb
    exact equalEndpointVectorClutchingTransvectionRightVector_eval_zero_of_ne (k := k) t x hb
  calc
    Polynomial.eval 1
        (equalEndpointPolynomialMulModule.toPolynomial k
          (equalEndpointVectorClutchingTransvectionRightVector k t x a)) =
        Polynomial.eval 1 (equalEndpointPolynomialMulModule.toPolynomial k (x a)) := hone
    _ = ∑ b : n,
          g a b * Polynomial.eval 0
            (equalEndpointPolynomialMulModule.toPolynomial k (x b)) := by
          simpa [equalEndpointPolynomialMulModule.toPolynomial] using hx a
    _ = ∑ b : n, (g * t.toMatrix) a b *
          Polynomial.eval 0
            (equalEndpointPolynomialMulModule.toPolynomial k
              (equalEndpointVectorClutchingTransvectionRightVector k t x b)) := by
          exact (equalEndpointVectorClutchingTransvectionRight_endpoint_sum (k := k)
            g t
            (fun b => Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x b)))
            (fun b => Polynomial.eval 0
              (equalEndpointPolynomialMulModule.toPolynomial k
                (equalEndpointVectorClutchingTransvectionRightVector k t x b)))
            hzero_i hzero_ne a).symm

/-- Helper for Chap10 Example 10 55 5: applying the inverse left transvection vector map after
the left transvection vector map is the identity. -/
theorem equalEndpointVectorClutchingTransvectionLeftVector_inv_apply
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingTransvectionLeftVector k t.inv
        (equalEndpointVectorClutchingTransvectionLeftVector k t x) = x := by
  -- The inverse has the same source and target rows and coefficient `-c`, so the two correction
  -- terms cancel in the only changed coordinate.
  funext i
  by_cases hi : i = t.i
  · subst i
    have hpoly :
        equalEndpointPolynomialMulModule.toPolynomial k (x t.i) +
            (Polynomial.C t.c * Polynomial.X) *
              equalEndpointPolynomialMulModule.toPolynomial k (x t.j) +
          Polynomial.X * equalEndpointPolynomialMulModule.toPolynomial k (x t.j) *
            Polynomial.C (-t.c) =
        equalEndpointPolynomialMulModule.toPolynomial k (x t.i) := by
      rw [Polynomial.C_neg]
      ring
    simpa [equalEndpointVectorClutchingTransvectionLeftVector,
      Matrix.TransvectionStruct.inv_i, Matrix.TransvectionStruct.inv_j,
      Matrix.TransvectionStruct.inv_c, t.hij.symm,
      equalEndpointPolynomialMulModule.toPolynomial] using hpoly
  · have hi_inv : i ≠ t.inv.i := by
      simpa only [Matrix.TransvectionStruct.inv_i] using hi
    simpa [equalEndpointVectorClutchingTransvectionLeftVector,
      Matrix.TransvectionStruct.inv_i, hi, hi_inv]

/-- Helper for Chap10 Example 10 55 5: applying the left transvection vector map after its
inverse vector map is the identity. -/
theorem equalEndpointVectorClutchingTransvectionLeftVector_apply_inv
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingTransvectionLeftVector k t
        (equalEndpointVectorClutchingTransvectionLeftVector k t.inv x) = x := by
  -- This is the previous cancellation identity applied to the inverse transvection.
  simpa [Matrix.TransvectionStruct.inv, equalEndpointVectorClutchingTransvectionLeftVector,
    equalEndpointPolynomialMulModule.toPolynomial] using
    (equalEndpointVectorClutchingTransvectionLeftVector_inv_apply (k := k) t.inv x)

/-- Helper for Chap10 Example 10 55 5: applying the inverse right transvection vector map after
the right transvection vector map is the identity. -/
theorem equalEndpointVectorClutchingTransvectionRightVector_inv_apply
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingTransvectionRightVector k t.inv
        (equalEndpointVectorClutchingTransvectionRightVector k t x) = x := by
  -- The inverse right operation uses the same endpoint path with coefficient `-c`, so the
  -- correction terms cancel in the changed coordinate.
  funext i
  by_cases hi : i = t.i
  · subst i
    have hpoly :
        equalEndpointPolynomialMulModule.toPolynomial k (x t.i) +
            (Polynomial.C t.c * (Polynomial.X - Polynomial.C (1 : k))) *
              equalEndpointPolynomialMulModule.toPolynomial k (x t.j) +
          (Polynomial.X - Polynomial.C (1 : k)) *
              equalEndpointPolynomialMulModule.toPolynomial k (x t.j) * Polynomial.C (-t.c) =
        equalEndpointPolynomialMulModule.toPolynomial k (x t.i) := by
      rw [Polynomial.C_neg]
      ring
    simpa [equalEndpointVectorClutchingTransvectionRightVector,
      Matrix.TransvectionStruct.inv_i, Matrix.TransvectionStruct.inv_j,
      Matrix.TransvectionStruct.inv_c, t.hij.symm,
      equalEndpointPolynomialMulModule.toPolynomial] using hpoly
  · have hi_inv : i ≠ t.inv.i := by
      simpa only [Matrix.TransvectionStruct.inv_i] using hi
    simpa [equalEndpointVectorClutchingTransvectionRightVector,
      Matrix.TransvectionStruct.inv_i, hi, hi_inv]

/-- Helper for Chap10 Example 10 55 5: applying the right transvection vector map after its
inverse vector map is the identity. -/
theorem equalEndpointVectorClutchingTransvectionRightVector_apply_inv
    {n : Type u} [DecidableEq n]
    (t : Matrix.TransvectionStruct n k)
    (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingTransvectionRightVector k t
        (equalEndpointVectorClutchingTransvectionRightVector k t.inv x) = x := by
  -- This is the inverse-cancellation identity with `t` replaced by `t⁻¹`.
  simpa [Matrix.TransvectionStruct.inv, equalEndpointVectorClutchingTransvectionRightVector,
    equalEndpointPolynomialMulModule.toPolynomial] using
    (equalEndpointVectorClutchingTransvectionRightVector_inv_apply (k := k) t.inv x)

/-- Helper for Chap10 Example 10 55 5: identity vector clutching is coordinatewise membership
in the equal-endpoint ring. -/
theorem equalEndpointVectorClutchingCondition_one_iff
    {n : Type u} [Fintype n] [DecidableEq n]
    (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingCondition (k := k) (1 : Matrix n n k) x ↔
      ∀ i : n, equalEndpointPolynomialMulModule.toPolynomial k (x i) ∈ R := by
  -- The identity matrix makes the row equation compare the two endpoint values of each
  -- coordinate separately.
  constructor
  · intro hx i
    rw [Polynomial.mem_equalEndpoint]
    have hi := hx i
    simpa [equalEndpointVectorClutchingCondition, Matrix.one_apply,
      equalEndpointPolynomialMulModule.toPolynomial, Polynomial.coeff_zero_eq_eval_zero, eq_comm]
      using hi
  · intro hx i
    have hi : Polynomial.eval 0 (x i : Polynomial k) =
        Polynomial.eval 1 (x i : Polynomial k) := by
      have hmem := (Polynomial.mem_equalEndpoint
        (equalEndpointPolynomialMulModule.toPolynomial k (x i))).mp (hx i)
      simpa [equalEndpointPolynomialMulModule.toPolynomial, Polynomial.coeff_zero_eq_eval_zero]
        using hmem
    simpa [equalEndpointVectorClutchingCondition, Matrix.one_apply,
      Polynomial.coeff_zero_eq_eval_zero, hi.symm]

/-- Helper for Chap10 Example 10 55 5: a right-associated fold of left transvections is the
corresponding product of transvection matrices acting on the left. -/
theorem equalEndpointTransvectionList_foldr_normalForm
    {n : Type u} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) (L : List (Matrix.TransvectionStruct n k)) :
    L.foldr (fun t A => t.toMatrix * A) g =
      (L.map Matrix.TransvectionStruct.toMatrix).prod * g := by
  -- Induct through the list so every fold step becomes one associative matrix multiplication.
  induction L with
  | nil =>
      simp
  | cons t L ih =>
      simpa [ih, mul_assoc]

/-- Helper for Chap10 Example 10 55 5: a left-associated fold of right transvections is the
corresponding product of transvection matrices acting on the right. -/
theorem equalEndpointTransvectionList_foldl_normalForm
    {n : Type u} [Fintype n] [DecidableEq n]
    (g : Matrix n n k) (L : List (Matrix.TransvectionStruct n k)) :
    L.foldl (fun A t => A * t.toMatrix) g =
      g * (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  -- Generalize the starting matrix so the induction hypothesis rewrites the accumulated product.
  induction L generalizing g with
  | nil =>
      simp
  | cons t L ih =>
      simpa [ih, mul_assoc]

end
