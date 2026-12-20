/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.Dioph

/-!
# Multivariate polynomials for Diophantine relations

`Hilbert10.toDiophPoly` sends a multivariate integer polynomial to its
integer-valued evaluation function on tuples of natural numbers. Conversely,
every function in `Poly` agrees on these tuples with some multivariate
integer polynomial.

`MvPolynomial.RepresentsNat` expresses that a relation holds at an input tuple
exactly when the tuple extends to a natural-number zero of a given polynomial.
-/

@[expose] public section

namespace Hilbert10

open MvPolynomial

variable {α β : Type*}

/-- The ring homomorphism sending a multivariate integer polynomial to the corresponding
`Poly`, i.e. to its evaluation function on natural-number valuations. -/
def toDiophPoly : MvPolynomial α ℤ →+* Poly α :=
  eval₂Hom (Int.castRingHom (Poly α)) Poly.proj

/-- The ring homomorphism maps each generator `X i` to `Poly.proj i`. -/
@[simp]
theorem toDiophPoly_X (i : α) : toDiophPoly (X i : MvPolynomial α ℤ) = Poly.proj i := by
  simp [toDiophPoly]

/-- The integer cast into `Poly α` is the constant function. -/
@[simp]
theorem Poly.intCast_apply (n : ℤ) (x : α → ℕ) : ((n : Poly α)) x = n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; simp [ih]
  | pred k ih => push_cast at ih ⊢; simp [ih]

/-- The ring homomorphism maps an integer constant polynomial `C n` to `Poly.const n`. -/
@[simp]
theorem toDiophPoly_C (n : ℤ) : toDiophPoly (C n : MvPolynomial α ℤ) = Poly.const n := by
  ext x
  simp [toDiophPoly]

/-- Evaluating the `Poly` produced by `toDiophPoly` at a natural-number valuation agrees
with evaluating the original polynomial at the corresponding integer valuation. -/
@[simp]
theorem toDiophPoly_apply (p : MvPolynomial α ℤ) (x : α → ℕ) :
    toDiophPoly p x = eval (fun i => (x i : ℤ)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Every `Poly` agrees, at natural-number valuations, with some multivariate integer
polynomial.

This is an existence statement rather than a function: `Poly.induction` eliminates into
`Prop` only, so nothing here extracts syntax from a `Poly`. Note also where finiteness
enters — the `MvPolynomial` produced has finite support by construction, whereas the
variable type of the `Poly` may be arbitrary. -/
theorem exists_mvPolynomial (p : Poly α) :
    ∃ q : MvPolynomial α ℤ, ∀ x : α → ℕ, eval (fun i => (x i : ℤ)) q = p x := by
  induction p using Poly.induction with
  | H1 i => exact ⟨X i, fun x => by simp⟩
  | H2 n => exact ⟨C n, fun x => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf - qg, fun x => by simp [hqf, hqg]⟩
  | H4 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf * qg, fun x => by simp [hqf, hqg]⟩

/-- `p.RepresentsNat R` says that the polynomial `p`, in input variables `α` and witness
variables `β`, represents the relation `R` on `α`-tuples of naturals: `R x` holds exactly
when `p` has a natural-number root extending `x`.

The variable types are deliberately left general; the finite `Fin n ⊕ Fin m` shape belongs
to the normal-form theorem, not to this definition. -/
def RepresentsNat (p : MvPolynomial (α ⊕ β) ℤ) (R : (α → ℕ) → Prop) : Prop :=
  ∀ x : α → ℕ, R x ↔ ∃ y : β → ℕ,
    eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ))) p = 0

/-- Pointwise logical equivalence of represented relations transports a `RepresentsNat` proof. -/
theorem RepresentsNat.congr {p : MvPolynomial (α ⊕ β) ℤ} {R S : (α → ℕ) → Prop}
    (h : RepresentsNat p R) (hRS : ∀ x, R x ↔ S x) : RepresentsNat p S :=
  fun x => (hRS x).symm.trans (h x)

end Hilbert10
