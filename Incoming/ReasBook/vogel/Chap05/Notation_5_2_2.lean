/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Complex.Coordinates
public import ReasLib.Analysis.Fourier.Circulant
public import ReasLib.Analysis.Fourier.Matrix
public import ReasLib.Data.Fin.Periodic
public import ReasLib.LinearAlgebra.Matrix.Circulant
public import ReasLib.LinearAlgebra.Matrix.Convolution
public import ReasLib.LinearAlgebra.Matrix.Vec

/-!
# Two-dimensional Fourier transforms and periodic convolution

Equation (5.39) uses the unnormalized forward transform `fft2` on rectangular arrays
and its reciprocally scaled inverse `ifft2`. Equation (5.41) expresses periodic
convolution as the inverse transform of a pointwise product of forward transforms.
-/

open scoped Matrix BigOperators Kronecker Complex.FiniteDimensional

/- vogel | Chap05.Notation_5_2_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Notation_5_2_2
Notation 5.2.2-extra-3. Equation (5.41): convolving `f`
with the periodic extension `t^ext` of `t` agrees with applying `ifft2` to the
pointwise product of `fft2 t` and `fft2 f`. -/
#check (_root_.Matrix.discreteConvolution2D_periodicExtension_eq_inverseDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t f : ℂ^[n_x, n_y]),
    Matrix.discreteConvolution2D
        (Matrix.periodicExtension n_x.pos_of_neZero n_y.pos_of_neZero t) f =
      Matrix.inverseDFT2D n_x n_y
        (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f)))

#check (_root_.Matrix.unnormalizedDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y],
    ℂ^[n_x, n_y] → ℂ^[n_x, n_y])

#check (_root_.Matrix.unnormalizedDFT2D_def :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (f : ℂ^[n_x, n_y]),
    Matrix.unnormalizedDFT2D n_x n_y f =
      ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) •
        (Matrix.normalizedFourier n_x * f * (Matrix.normalizedFourier n_y)ᵀ))

#check (_root_.Matrix.unnormalizedDFT2D_apply_exp :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (f : ℂ^[n_x, n_y]) (i : Fin n_x) (j : Fin n_y),
    Matrix.unnormalizedDFT2D n_x n_y f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        f i' j' *
          Complex.exp
            (-Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))))

#check (_root_.Matrix.inverseDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y],
    ℂ^[n_x, n_y] → ℂ^[n_x, n_y])

#check (_root_.Matrix.inverseDFT2D_def :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (g : ℂ^[n_x, n_y]),
    Matrix.inverseDFT2D n_x n_y g =
      (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) •
        ((Matrix.normalizedFourier n_x)ᴴ * g * ((Matrix.normalizedFourier n_y)ᴴ)ᵀ))

#check (_root_.Matrix.inverseDFT2D_apply_exp :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (g : ℂ^[n_x, n_y]) (i : Fin n_x) (j : Fin n_y),
    Matrix.inverseDFT2D n_x n_y g i j =
      (n_x * n_y : ℂ)⁻¹ *
        ∑ i' : Fin n_x, ∑ j' : Fin n_y,
          g i' j' *
            Complex.exp
              (Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))))

#check (_root_.Matrix.vec_unnormalizedDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (f : ℂ^[n_x, n_y]),
    Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y f) =
      (((Real.sqrt n_x : ℂ) * Real.sqrt n_y) •
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x))) *ᵥ Matrix.vec f)

#check (_root_.Matrix.vec_inverseDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (g : ℂ^[n_x, n_y]),
    Matrix.vec (Matrix.inverseDFT2D n_x n_y g) =
      ((((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) •
        (((Matrix.normalizedFourier n_y)ᴴ) ⊗ₖ ((Matrix.normalizedFourier n_x)ᴴ))) *ᵥ Matrix.vec g)

#check (_root_.Matrix.normalizedFourier_mul_rightShift :
  ∀ (n : ℕ) [NeZero n],
    Matrix.normalizedFourier n * Matrix.circulantRightShift (α := ℂ) n =
      Matrix.diagonal (Matrix.cyclicFourierSpectrum n) * Matrix.normalizedFourier n)

#check (_root_.Matrix.normalizedFourier_mul_rightShift_pow :
  ∀ (n : ℕ) [NeZero n] (m : ℕ),
    Matrix.normalizedFourier n * (Matrix.circulantRightShift (α := ℂ) n ^ m) =
      Matrix.diagonal (fun i ↦ Matrix.cyclicFourierSpectrum n i ^ m) * Matrix.normalizedFourier n)

#check (_root_.Matrix.vec_unnormalizedDFT2D_apply_sum :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t : ℂ^[n_x, n_y]) (q : Fin n_y × Fin n_x),
    Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t) q =
      ∑ p : Fin n_y × Fin n_x,
        t p.2 p.1 *
          (Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
            Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ)))

#check (_root_.Matrix.kroneckerFourier_mul_bccb :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t : ℂ^[n_x, n_y]),
    ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) * Matrix.bccb t =
      Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)))

/- Helper for Notation 5.2.2-extra-3: reducing an integer difference modulo a positive period
recovers the corresponding subtraction in `Fin n`. -/
#check (_root_.Fin.periodicIndex_natCast_sub_natCast :
  ∀ {n : ℕ} (h : 0 < n) (i k : Fin n),
    Fin.periodicIndex n h (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = i - k)

/- Helper for Notation 5.2.2-extra-3: the HTTB matrix of the periodic extension of `c` is the
circulant matrix generated by `Matrix.vec c`. -/
#check (_root_.Matrix.bttb_periodicExtension_eq_bccb (α := ℂ) :
  ∀ {n_x n_y : ℕ} (h_x : 0 < n_x) (h_y : 0 < n_y) (c : ℂ^[n_x, n_y]),
    Matrix.bttb n_x n_y (Matrix.periodicExtension h_x h_y c) = Matrix.bccb c)

section

variable {n : ℕ} [NeZero n] (m : ℕ) (j k : Fin n)

/- Helper for Notation 5.2.2-extra-3: the complex right-shift matrix sends the `k`th standard
basis vector to the basis vector at `finRotate n k`. -/
#check (_root_.Matrix.circulantRightShift_mulVec_single_one k :
  Matrix.circulantRightShift (α := ℂ) n *ᵥ Pi.single k (1 : ℂ) =
      Pi.single (finRotate n k) (1 : ℂ))

/- Helper for Notation 5.2.2-extra-3: the `m`th power of the complex right-shift matrix sends the
`k`th standard basis vector to the basis vector at `((finRotate n)^[m]) k`. -/
#check (_root_.Matrix.circulantRightShift_pow_mulVec_single m k :
  (Matrix.circulantRightShift (α := ℂ) n ^ m) *ᵥ Pi.single k (1 : ℂ) =
      Pi.single (((finRotate n)^[m]) k) (1 : ℂ))

/- Helper for Notation 5.2.2-extra-3: the circulant basis matrix generated by `Pi.single j 1`
acts on the `k`th standard basis vector by translating it to `k + j`. -/
#check (_root_.Matrix.circulant_single_one_mulVec_single j k :
  Matrix.circulant (Pi.single j (1 : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
      Pi.single (k + j) (1 : ℂ))

/- Helper for Notation 5.2.2-extra-3: the `j`th power of the complex right-shift matrix is the
circulant basis matrix generated by `Pi.single j 1`. -/
#check (_root_.Matrix.circulantRightShift_pow_eq_circulant_single_one j :
  Matrix.circulantRightShift (α := ℂ) n ^ (j : ℕ) = Matrix.circulant (Pi.single j (1 : ℂ)))

end

section

variable (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x) (t A B : ℂ^[n_x, n_y])

#check (_root_.Matrix.circulant_single_prod_eq_kronecker_shift_pow n_x n_y j i :
  Matrix.circulant (Pi.single (j, i) (1 : ℂ)) =
      ((Matrix.circulantRightShift (α := ℂ) n_y) ^ (j : ℕ)) ⊗ₖ
        ((Matrix.circulantRightShift (α := ℂ) n_x) ^ (i : ℕ)))

/- Vectorizing the Hadamard product gives diagonal multiplication by the
vectorized left factor. -/
#check (_root_.Matrix.vec_hadamard_eq_diagonal_mulVec A B :
  Matrix.vec (Matrix.hadamard A B) = Matrix.diagonal (Matrix.vec A) *ᵥ Matrix.vec B)

#check (_root_.Matrix.sum_smul_circulant_single_eq t.vec :
  ∑ p : Fin n_y × Fin n_x, t p.2 p.1 • Matrix.circulant (Pi.single p (1 : ℂ)) =
      Matrix.circulant t.vec)

end
