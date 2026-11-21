module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

public section

open scoped Matrix BigOperators Kronecker

noncomputable section

namespace Matrix

/-- The primitive Fourier root `w = exp (-2πi/n)` for the cyclic Fourier matrix on `Fin n`. -/
@[expose] def cyclicFourierRoot (n : ℕ) [NeZero n] : ℂ :=
  ZMod.stdAddChar (-1 : ZMod n)

/-- `Matrix.cyclicFourierRoot` is the standard additive character on `ZMod n` evaluated at `-1`. -/
theorem cyclicFourierRoot_eq_stdAddChar (n : ℕ) [NeZero n] :
    Matrix.cyclicFourierRoot n = ZMod.stdAddChar (-1 : ZMod n) :=
  rfl

/-- The diagonal spectrum `k ↦ w^k` associated with `Matrix.cyclicFourierRoot`. -/
@[expose] def cyclicFourierSpectrum (n : ℕ) [NeZero n] : Fin n → ℂ :=
  fun k ↦ Matrix.cyclicFourierRoot n ^ (k : ℕ)

/-- The normalized Fourier matrix on `Fin n` with entries `w^(i * j) / √n` for
the negative-sign root `w = exp (-2πi/n)`. -/
@[expose] def normalizedFourier (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ Matrix.cyclicFourierRoot n ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n

/-- The exponential formula `w = exp (-Complex.I * 2 * Real.pi / n)` for `Matrix.cyclicFourierRoot`. -/
theorem cyclicFourierRoot_eq_exp (n : ℕ) [NeZero n] :
    Matrix.cyclicFourierRoot n = Complex.exp (-Complex.I * 2 * Real.pi / n) := by
  rw [Matrix.cyclicFourierRoot_eq_stdAddChar]
  simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
    (ZMod.stdAddChar_coe (N := n) (-1))

/-- The diagonal spectrum of the Fourier diagonalization is `k ↦ w^k`. -/
theorem cyclicFourierSpectrum_apply (n : ℕ) [NeZero n] (k : Fin n) :
    Matrix.cyclicFourierSpectrum n k = Matrix.cyclicFourierRoot n ^ (k : ℕ) :=
  rfl

/-- The entries of the normalized Fourier matrix are powers of the cyclic Fourier root
divided by the real square root of the dimension. -/
theorem normalizedFourier_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    Matrix.normalizedFourier n i j =
      Matrix.cyclicFourierRoot n ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n :=
  rfl

/-- The normalized Fourier matrix belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem normalizedFourier_mem_unitaryGroup (n : ℕ) [NeZero n] :
    Matrix.normalizedFourier n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases n with
  | zero =>
      cases NeZero.ne 0 rfl
  | succ n =>
      let t : ZMod (n + 1) := (((i : ℕ) : ZMod (n + 1)) - (((j : ℕ) : ZMod (n + 1))))
      have hnonneg : 0 ≤ (n + 1 : ℝ) := by
        positivity
      have hsqR : Real.sqrt (n + 1) * Real.sqrt (n + 1) = (n + 1 : ℝ) := by
        exact Real.mul_self_sqrt hnonneg
      have hsq : ((Real.sqrt (n + 1) : ℂ) * Real.sqrt (n + 1)) = (n + 1 : ℂ) := by
        exact_mod_cast hsqR
      have hinv :
          ((Real.sqrt (n + 1) : ℂ)⁻¹) * (Real.sqrt (n + 1) : ℂ)⁻¹ = ((n + 1 : ℂ)⁻¹) := by
        simpa [mul_inv_rev] using congrArg Inv.inv hsq
      have hconj (a : ZMod (n + 1)) : star (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
        rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
        have htoCircle : ZMod.toCircle (-a) = (ZMod.toCircle a)⁻¹ := by
          simpa using AddChar.map_neg_eq_inv (ZMod.toCircle (N := n + 1)) a
        calc
          star (((ZMod.toCircle (-a) : Circle) : ℂ)) =
              (((ZMod.toCircle (-a) : Circle) : ℂ))⁻¹ := by
            simpa using (Circle.coe_inv_eq_conj (ZMod.toCircle (-a))).symm
          _ = ((ZMod.toCircle a : Circle) : ℂ) := by
            rw [htoCircle]
            simp
      have hterm (k : Fin (n + 1)) :
          star (Matrix.normalizedFourier (n + 1) k i) * Matrix.normalizedFourier (n + 1) k j =
            ((n + 1 : ℂ)⁻¹) * ZMod.stdAddChar ((((k : ℕ) : ZMod (n + 1)) * t)) := by
        -- Reduce each entry of `star F * F` to one additive character evaluation.
        simp only [Matrix.normalizedFourier, Matrix.cyclicFourierRoot_eq_stdAddChar, RCLike.star_def]
        rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow]
        rw [nsmul_eq_mul, nsmul_eq_mul]
        simp_rw [div_eq_mul_inv]
        have hstarFactor :
            (starRingEnd ℂ)
                (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) =
              ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) *
                (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹) := by
          rw [map_mul]
          have hneg :
              (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) =
                -(((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1))) := by
            ring
          rw [hneg]
          have hchar :
              (starRingEnd ℂ) (ZMod.stdAddChar (-(((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1))))) =
                ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) := by
            simpa [RCLike.star_def] using
              hconj (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)))
          rw [hchar]
          simp
        have hleft :
            (starRingEnd ℂ)
                (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) *
                (ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) =
              (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) *
                (ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) := by
          rw [hstarFactor]
        have hmul :
            ZMod.stdAddChar ((((k : ℕ) : ZMod (n + 1)) * (((i : ℕ) : ZMod (n + 1))) * 1)) *
                (Real.sqrt (n + 1) : ℂ)⁻¹ *
                (ZMod.stdAddChar
                    ((((k : ℕ) : ZMod (n + 1)) * (((j : ℕ) : ZMod (n + 1))) * (-1))) *
                  (Real.sqrt (n + 1) : ℂ)⁻¹) =
              (((Real.sqrt (n + 1) : ℂ)⁻¹) * (Real.sqrt (n + 1) : ℂ)⁻¹) *
                (ZMod.stdAddChar
                    ((((k : ℕ) : ZMod (n + 1)) * (((i : ℕ) : ZMod (n + 1))) * 1)) *
                  ZMod.stdAddChar
                    ((((k : ℕ) : ZMod (n + 1)) * (((j : ℕ) : ZMod (n + 1))) * (-1)))) := by
          ring
        have harg :
            ((((k : ℕ) : ZMod (n + 1)) * (((i : ℕ) : ZMod (n + 1))) * 1)) +
                ((((k : ℕ) : ZMod (n + 1)) * (((j : ℕ) : ZMod (n + 1))) * (-1))) =
              (((k : ℕ) : ZMod (n + 1)) * t) := by
          calc
            ((((k : ℕ) : ZMod (n + 1)) * (((i : ℕ) : ZMod (n + 1))) * 1)) +
                ((((k : ℕ) : ZMod (n + 1)) * (((j : ℕ) : ZMod (n + 1))) * (-1))) =
                  ((((k : ℕ) : ZMod (n + 1)) * (((i : ℕ) : ZMod (n + 1)))) -
                    (((k : ℕ) : ZMod (n + 1)) * (((j : ℕ) : ZMod (n + 1))))) := by
                  ring
            _ = (((k : ℕ) : ZMod (n + 1)) *
                  ((((i : ℕ) : ZMod (n + 1))) - (((j : ℕ) : ZMod (n + 1))))) := by
                  ring
            _ = (((k : ℕ) : ZMod (n + 1)) * t) := by
                  rfl
        have harg' :
            (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) +
                (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) =
              (((k : ℕ) : ZMod (n + 1)) * t) := by
          simpa using harg
        change
          (starRingEnd ℂ)
              (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) *
              (ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) =
            ((n + 1 : ℂ)⁻¹) * ZMod.stdAddChar ((((k : ℕ) : ZMod (n + 1)) * t))
        calc
          (starRingEnd ℂ)
              (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) *
              (ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) =
              (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) *
                (ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1)) *
                  (((Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) := by
                convert hleft using 1
          _ = (((Real.sqrt (n + 1) : ℂ)⁻¹) * (Real.sqrt (n + 1) : ℂ)⁻¹) *
                (ZMod.stdAddChar (((((k : ℕ) * (i : ℕ)) : ℕ) : ZMod (n + 1)) * 1) *
                  ZMod.stdAddChar (((((k : ℕ) * (j : ℕ)) : ℕ) : ZMod (n + 1)) * (-1))) := by
                simpa using hmul
          _ = ((n + 1 : ℂ)⁻¹) * ZMod.stdAddChar ((((k : ℕ) : ZMod (n + 1)) * t)) := by
                rw [hinv, ← AddChar.map_add_eq_mul, harg']
      have hsumZ :
          ∑ x : ZMod (n + 1), ZMod.stdAddChar (x * t) =
            if t = 0 then (n + 1 : ℂ) else 0 := by
        rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar (n + 1)), ZMod.card]
        split_ifs <;> simp
      have hsum :
          ∑ k : Fin (n + 1), ZMod.stdAddChar (((k : ℕ) : ZMod (n + 1)) * t) =
            if t = 0 then (n + 1 : ℂ) else 0 := by
        -- The character sum is `n + 1` on the diagonal and vanishes off the diagonal.
        let e := (ZMod.finEquiv (n + 1)).toEquiv
        calc
          ∑ k : Fin (n + 1), ZMod.stdAddChar (((k : ℕ) : ZMod (n + 1)) * t) =
              ∑ k : Fin (n + 1), ZMod.stdAddChar (e k * t) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hk : ((k : ℕ) : ZMod (n + 1)) = e k := by
                  apply Fin.ext
                  exact ZMod.val_natCast_of_lt k.is_lt
                rw [hk]
          _ = ∑ x : ZMod (n + 1), ZMod.stdAddChar (x * t) :=
            e.sum_comp (fun x ↦ ZMod.stdAddChar (x * t))
          _ = if t = 0 then (n + 1 : ℂ) else 0 := hsumZ
      have ht0 : t = 0 ↔ i = j := by
        constructor
        · intro ht
          apply Fin.ext
          have hijVal :
              ((((i : ℕ) : ZMod (n + 1))).val) = ((((j : ℕ) : ZMod (n + 1))).val) := by
            exact congrArg ZMod.val (sub_eq_zero.mp ht)
          simpa [ZMod.val_natCast_of_lt i.is_lt, ZMod.val_natCast_of_lt j.is_lt] using hijVal
        · intro hij
          simp [t, hij]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.star_apply, hterm]
      calc
        ∑ k : Fin (n + 1), ((n + 1 : ℂ)⁻¹) * ZMod.stdAddChar ((((k : ℕ) : ZMod (n + 1)) * t)) =
            ((n + 1 : ℂ)⁻¹) * (if t = 0 then (n + 1 : ℂ) else 0) := by
              rw [← Finset.mul_sum, hsum]
        _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j := by
              rw [Matrix.one_apply]
              by_cases hij : i = j
              · rw [if_pos hij, if_pos (ht0.mpr hij)]
                have hcard : (n + 1 : ℂ) ≠ 0 := by
                  exact_mod_cast Nat.succ_ne_zero n
                field_simp [hcard]
              · rw [if_neg hij, if_neg (mt ht0.mp hij)]
                simp

/-- The normalized Fourier matrix packaged as an element of `Matrix.unitaryGroup (Fin n) ℂ`. -/
def normalizedFourierUnitary (n : ℕ) [NeZero n] : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.normalizedFourier n, Matrix.normalizedFourier_mem_unitaryGroup n⟩

/-- For nonzero dimensions `n_y` and `n_x`, the Kronecker product of their normalized
Fourier matrices is unitary on `Fin n_y × Fin n_x`. -/
theorem normalizedFourier_kronecker_mem_unitaryGroup (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x ∈
      Matrix.unitaryGroup (Fin n_y × Fin n_x) ℂ := by
  simpa using
    (Matrix.kronecker_mem_unitary
      (Matrix.normalizedFourier_mem_unitaryGroup n_y)
      (Matrix.normalizedFourier_mem_unitaryGroup n_x))

/-- For nonzero dimensions `n_y` and `n_x`, the conjugate transpose of the Kronecker product
of their normalized Fourier matrices times that product is the identity. -/
theorem normalizedFourier_kronecker_conjTranspose_mul (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    (Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x)ᴴ *
        (Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x) =
      1 :=
  Matrix.mem_unitaryGroup_iff'.mp <| normalizedFourier_kronecker_mem_unitaryGroup n_x n_y

/-- The sum of powers of the cyclic Fourier root over a full period is `n` at zero
frequency and vanishes at every nonzero frequency. -/
theorem cyclicFourierRoot_orthogonality (n : ℕ) [NeZero n] (k : Fin n) :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) =
      if k = 0 then (n : ℂ) else 0 := by
  classical
  cases n with
  | zero => cases NeZero.ne 0 rfl
  | succ n =>
      let e := (ZMod.finEquiv (n + 1)).toEquiv
      have cast_eq (j : Fin (n + 1)) : ((j : ℕ) : ZMod (n + 1)) = e j := by
        apply Fin.ext
        exact ZMod.val_natCast_of_lt j.is_lt
      have shift_eq_zero : -(e k) = 0 ↔ k = 0 := by
        rw [neg_eq_zero]
        have zero_image : e 0 = 0 := map_zero (ZMod.finEquiv (n + 1))
        rw [← zero_image, e.injective.eq_iff]
      calc
        ∑ j : Fin (n + 1), Matrix.cyclicFourierRoot (n + 1) ^ ((j : ℕ) * (k : ℕ)) =
            ∑ j : Fin (n + 1), ZMod.stdAddChar (e j * -(e k)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.cyclicFourierRoot_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow,
                nsmul_eq_mul, Nat.cast_mul, cast_eq j, cast_eq k]
              simp
        _ = ∑ z : ZMod (n + 1), ZMod.stdAddChar (z * -(e k)) :=
          e.sum_comp (fun z ↦ ZMod.stdAddChar (z * -(e k)))
        _ = if k = 0 then ((n + 1 : ℕ) : ℂ) else 0 := by
          rw [AddChar.sum_mulShift (-(e k)) (ZMod.isPrimitive_stdAddChar (n + 1)),
            ZMod.card]
          by_cases hk : k = 0
          · rw [if_pos hk, if_pos (shift_eq_zero.mpr hk)]
          · rw [if_neg hk, if_neg (mt shift_eq_zero.mp hk), Nat.cast_zero]

/-- The normalized discrete Fourier transform as a continuous linear endomorphism of
`EuclideanSpace ℂ (Fin n)`. -/
@[expose] def normalizedFourierCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.normalizedFourier n)

/-- The underlying linear map of the continuous Fourier transform is the Euclidean
linear map of the normalized Fourier matrix. -/
@[simp] theorem normalizedFourierCLM_toLinearMap (n : ℕ) [NeZero n] :
    (Matrix.normalizedFourierCLM n).toLinearMap =
      Matrix.toEuclideanLin (Matrix.normalizedFourier n) :=
  rfl

/-- Applying the continuous Fourier transform agrees with applying the Euclidean
linear map of the normalized Fourier matrix. -/
@[simp] theorem normalizedFourierCLM_apply (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.normalizedFourierCLM n x = Matrix.toEuclideanLin (Matrix.normalizedFourier n) x :=
  rfl

/-- The continuous Euclidean endomorphism induced by the normalized Fourier matrix is unitary. -/
theorem normalizedFourierCLM_mem_unitary (n : ℕ) [NeZero n] :
    Matrix.normalizedFourierCLM n ∈
      unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  simpa only [Matrix.normalizedFourierCLM] using
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (Matrix.normalizedFourier_mem_unitaryGroup n)

/-- The linear action of the normalized Fourier matrix preserves the complex Euclidean inner
product. -/
theorem normalizedFourier_inner_preserving (n : ℕ) [NeZero n]
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
      (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y := by
  simpa only [Matrix.normalizedFourierCLM_apply] using
    ContinuousLinearMap.inner_map_map_of_mem_unitary (Matrix.normalizedFourierCLM_mem_unitary n) x y

/-- The linear action of the normalized Fourier matrix preserves the Euclidean norm. -/
theorem normalizedFourier_norm_preserving (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖ := by
  simpa only [Matrix.normalizedFourierCLM_apply] using
    ContinuousLinearMap.norm_map_of_mem_unitary (Matrix.normalizedFourierCLM_mem_unitary n) x

/-- The normalized discrete Fourier transform preserves the inner product of every pair of
complex Euclidean vectors and the norm of every such vector. -/
theorem normalizedFourier_inner_norm_preserving (n : ℕ) [NeZero n] :
    (∀ x y : EuclideanSpace ℂ (Fin n),
      inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
        (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y) ∧
    (∀ x : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖) :=
  ⟨Matrix.normalizedFourier_inner_preserving n, Matrix.normalizedFourier_norm_preserving n⟩

end Matrix
