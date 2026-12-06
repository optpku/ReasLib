/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.Polynomial.KroneckerSubstitution
public import ReasLib.Algebra.Polynomial.BalancedDigits

/-!
# Kronecker packing of dense polynomials

`Sendov.Classical.qrow` computes the coefficients of `(g₀ + g₁t + g₂t²) ^ k` as a `List (List ℤ)`.
That is correct but the kernel evaluates list recursion by interpretation, which costs
`Θ(k³)` interpreted steps: measured, `k = 24` takes two minutes and `k = 32` over twenty.

Kernel `Nat` arithmetic, by contrast, is GMP-backed and fast — a 4000-digit multiplication
and a 50th power are milliseconds.  So the fix is to change the *representation*, not the
algorithm: pack a dense polynomial into a single natural number by evaluating it at a base
`b = 2 ^ B` larger than every coefficient.  Multiplication of polynomials then becomes
multiplication of naturals, and the whole recurrence collapses to `base ^ k`, one
exponentiation.  Measured on the real shapes, `k = 46` drops from hours to about half a
second.

The arithmetic core uses `Nat.ofDigits` for natural Horner evaluation and
`Polynomial.Nat.unpack` to extract the first requested digits in ascending degree order.
The round trip `Polynomial.Nat.unpack_ofDigits` recovers the full list when the base is
positive and every coefficient is below it. The concatenation law shifts the second block
by the base raised to the length of the first block, as needed for two-dimensional packing.

Natural evaluation preserves coefficient-list addition, convolution and powers. For power
recovery it suffices that the base exceed the power's value at `1`, the sum of its
coefficients.

The recurrence's middle coefficient `g₁ = -2Dc` is signed. Signed packing uses the integer
Horner evaluator `Polynomial.Int.encoded`, and recovery uses balanced digits. At positive
base `b`, the balanced representative lies in `[-b/2, b/2)` and takes the negative
representative at a half-base tie. The strict bound `2 * |c| < b` for each coefficient
excludes the tie.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Pack -/
#check (_root_.Polynomial.Nat.unpack_ofDigits :
  ∀ (b : ℕ), 0 < b → ∀ p : List ℕ, (∀ a ∈ p, a < b) →
    Polynomial.Nat.unpack b p.length (Nat.ofDigits b p) = p)

#check (_root_.Nat.ofDigits : ℕ → List ℕ → ℕ)
#check (_root_.Nat.ofDigits_nil : ∀ {b : ℕ}, Nat.ofDigits b [] = 0)
#check (_root_.Nat.ofDigits_cons :
  ∀ {b a : ℕ} {p : List ℕ}, Nat.ofDigits b (a :: p) = a + b * Nat.ofDigits b p)
#check (_root_.Nat.ofDigits_append :
  ∀ {b : ℕ} {p q : List ℕ}, Nat.ofDigits b (p ++ q) =
    Nat.ofDigits b p + b ^ p.length * Nat.ofDigits b q)

#check (_root_.Polynomial.Nat.unpack : ℕ → ℕ → ℕ → List ℕ)
#check (_root_.Polynomial.Nat.unpack_zero :
  ∀ (b x : ℕ), Polynomial.Nat.unpack b 0 x = [])
#check (_root_.Polynomial.Nat.unpack_succ :
  ∀ (b m x : ℕ), Polynomial.Nat.unpack b (m + 1) x =
    (x % b) :: Polynomial.Nat.unpack b m (x / b))

#check (_root_.Polynomial.Nat.add : List ℕ → List ℕ → List ℕ)
#check (_root_.Polynomial.Nat.mul : List ℕ → List ℕ → List ℕ)
#check (_root_.Polynomial.Nat.pow : List ℕ → ℕ → List ℕ)
#check (_root_.Polynomial.Nat.ofDigits_add :
  ∀ (p q : List ℕ) (b : ℕ), Nat.ofDigits b (Polynomial.Nat.add p q) =
    Nat.ofDigits b p + Nat.ofDigits b q)
#check (_root_.Nat.mul_ofDigits :
  ∀ (a : ℕ) {b : ℕ} {q : List ℕ}, a * Nat.ofDigits b q =
    Nat.ofDigits b (q.map (fun c => a * c)))
#check (_root_.Polynomial.Nat.ofDigits_mul :
  ∀ (p q : List ℕ) (b : ℕ), Nat.ofDigits b (Polynomial.Nat.mul p q) =
    Nat.ofDigits b p * Nat.ofDigits b q)
#check (_root_.Polynomial.Nat.ofDigits_pow :
  ∀ (p : List ℕ) (b k : ℕ), Nat.ofDigits b (Polynomial.Nat.pow p k) = Nat.ofDigits b p ^ k)
#check (_root_.Polynomial.Nat.mem_le_ofDigits_one :
  ∀ (q : List ℕ) (a : ℕ), a ∈ q → a ≤ Nat.ofDigits 1 q)
#check (_root_.Polynomial.Nat.unpack_pow :
  ∀ (b : ℕ), 0 < b → ∀ (p : List ℕ) (k : ℕ), Nat.ofDigits 1 p ^ k < b →
    Polynomial.Nat.unpack b (Polynomial.Nat.pow p k).length (Nat.ofDigits b p ^ k) =
      Polynomial.Nat.pow p k)

#check (_root_.Polynomial.Int.encoded : ℤ → List ℤ → ℤ)
#check (_root_.Polynomial.Int.encoded_nil :
  ∀ (b : ℤ), Polynomial.Int.encoded b [] = 0)
#check (_root_.Polynomial.Int.encoded_cons :
  ∀ (b a : ℤ) (p : List ℤ), Polynomial.Int.encoded b (a :: p) =
    a + b * Polynomial.Int.encoded b p)
#check (_root_.Polynomial.Int.balancedDigit : ℤ → ℤ → ℤ)
#check (_root_.Polynomial.Int.unpackBalanced : ℤ → ℕ → ℤ → List ℤ)
#check (_root_.Polynomial.Int.unpackBalanced_zero :
  ∀ (b x : ℤ), Polynomial.Int.unpackBalanced b 0 x = [])
#check (_root_.Polynomial.Int.unpackBalanced_succ :
  ∀ (b : ℤ) (m : ℕ) (x : ℤ), Polynomial.Int.unpackBalanced b (m + 1) x =
    Polynomial.Int.balancedDigit b x ::
      Polynomial.Int.unpackBalanced b m ((x - Polynomial.Int.balancedDigit b x) / b))
#check (_root_.Polynomial.Int.balancedDigit_add_mul :
  ∀ (b c N : ℤ), 0 < b → 2 * |c| < b → Polynomial.Int.balancedDigit b (c + b * N) = c)
#check (_root_.Polynomial.Int.unpackBalanced_encoded :
  ∀ (b : ℤ), 0 < b → ∀ p : List ℤ, (∀ a ∈ p, 2 * |a| < b) →
    Polynomial.Int.unpackBalanced b p.length (Polynomial.Int.encoded b p) = p)
