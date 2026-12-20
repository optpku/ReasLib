/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Transforming a sesquilinear form by a rectangular matrix -/

public section

open Matrix

variable {R S n m : Type*} [CommSemiring R] [CommSemiring S] [Fintype n]
  [StarRing R] [StarRing S] (f : R →+* S)

lemma map_conjTranspose_mul_mul (hf : ∀ x, f (star x) = star (f x)) (z B : Matrix n n R) :
    (zᴴ * B * z).map f = (z.map f)ᴴ * B.map f * z.map f := by simp [conjTranspose_map _ hf]

lemma gram_mul {c : Type*} [Fintype m] (X : Matrix n m R) (J : Matrix n n R) (Y : Matrix m c R) :
    (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y := by simp [Matrix.mul_assoc]

variable [DecidableEq n]

lemma gram_mul_of_gram_eq {J J' J''} {x y : GL n R} (h : x.1ᴴ * J * x = J') (k : y.1ᴴ * J' * y =
  J'') : (x * y).1ᴴ * J * (x * y).1 = J'' := k ▸ h ▸ gram_mul ..

lemma gram_inv_of_gram_eq {J J'} {x : GL n R} (h : x.1ᴴ * J * x = J') : x⁻¹.1ᴴ * J' * x⁻¹ = J :=
  by simp [← h, ← gram_mul]

end
