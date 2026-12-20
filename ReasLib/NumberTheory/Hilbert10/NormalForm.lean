/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Diophantine.MvPolynomial
public import ReasLib.RingTheory.MvPolynomial.RightRename

/-!
# Finite polynomial normal form for Diophantine relations

A relation on a finite tuple of natural numbers is Diophantine exactly when it is
the set of inputs for which a multivariate polynomial with integer coefficients
vanishes at some tuple of natural-number witnesses. The input and witness
variables occupy the two summands of the polynomial's variable type.

The proof replaces Mathlib's Diophantine polynomial by a multivariate polynomial
and renames its finitely many used witness variables to `Fin m`. The normal form
for `Fin n` inputs then extends to any finite input type by reindexing.
-/

@[expose] public section

namespace Hilbert10

open MvPolynomial

variable {α β : Type*} {n : ℕ}

/-- Casting a `Sum.elim` of natural-valued tuples agrees with `Sum.elim` of the casts. -/
theorem sum_elim_cast (x : α → ℕ) (y : β → ℕ) :
    (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) = fun i => ((Sum.elim x y i : ℕ) : ℤ) := by
  funext i
  cases i <;> rfl

/-- A relation on finite tuples is Diophantine exactly when it is represented by an integer
multivariate polynomial in the input variables and finitely many witness variables. -/
theorem dioph_iff_exists_fin_mvPolynomial (R : (Fin n → ℕ) → Prop) :
    Dioph {x : Fin n → ℕ | R x} ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ), RepresentsNat p R := by
  constructor
  · rintro ⟨β, p, hp⟩
    have hp' : ∀ v : Fin n → ℕ, R v ↔ ∃ t : β → ℕ, p (Sum.elim v t) = 0 := hp
    obtain ⟨q, hq⟩ := exists_mvPolynomial p
    obtain ⟨m, f, hf, q', rfl⟩ := exists_fin_right_rename (σ := Fin n) q
    have key : ∀ (x : Fin n → ℕ) (t : β → ℕ),
        eval (Sum.elim (fun i => (x i : ℤ)) fun j => ((t (f j) : ℕ) : ℤ)) q' =
          p (Sum.elim x t) := by
      intro x t
      rw [← hq (Sum.elim x t), ← sum_elim_cast]
      exact (eval_of_exists_fin_right_rename _ rfl (fun i => (x i : ℤ)) fun b => (t b : ℤ)).symm
    refine ⟨m, q', fun x => ?_⟩
    rw [hp' x]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨fun j => t (f j), (key x t).trans ht⟩
    · rintro ⟨y, hy⟩
      classical
      refine ⟨Function.extend f y (fun _ => 0), ?_⟩
      rw [← key x (Function.extend f y fun _ => 0)]
      simpa only [hf.extend_apply] using hy
  · rintro ⟨m, p, hp⟩
    refine ⟨Fin m, toDiophPoly p, fun x => ?_⟩
    change R x ↔ _
    rw [hp x]
    exact exists_congr fun y => by rw [toDiophPoly_apply, ← sum_elim_cast]

/-- For any finite input type, the finite-tuple normal form transports along an equivalence
with `Fin n`, renaming only the input summand and retaining finite witness variables. -/
theorem dioph_iff_exists_finite_mvPolynomial {α : Type} [Finite α] (R : (α → ℕ) → Prop) :
    Dioph {x : α → ℕ | R x} ↔
      ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ), RepresentsNat p R := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hcomp : ∀ x : α → ℕ, (x ∘ e.symm) ∘ e = x := fun x => funext fun a => by simp
  constructor
  · intro hD
    have hFin : Dioph {v : Fin n → ℕ | R (v ∘ e)} :=
      Dioph.reindex_dioph (S := {x : α → ℕ | R x}) (Fin n) e hD
    obtain ⟨m, q, hq⟩ := (dioph_iff_exists_fin_mvPolynomial _).mp hFin
    refine ⟨m, rename (Sum.map e.symm id) q, fun x => ?_⟩
    have hx := hq (x ∘ e.symm)
    dsimp only at hx
    rw [hcomp] at hx
    refine hx.trans (exists_congr fun y => ?_)
    rw [eval_rename]
    have hfun : (Sum.elim (fun i : α => ((x i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ))
        ∘ Sum.map e.symm id
        = Sum.elim (fun i : Fin n => (((x ∘ e.symm) i : ℕ) : ℤ))
            fun j : Fin m => ((y j : ℕ) : ℤ) := by
      funext i
      cases i <;> rfl
    rw [hfun]
  · rintro ⟨m, p, hp⟩
    have hFin : Dioph {v : Fin n → ℕ | R (v ∘ e)} := by
      refine (dioph_iff_exists_fin_mvPolynomial _).mpr ⟨m, rename (Sum.map e id) p, fun v => ?_⟩
      refine (hp (v ∘ e)).trans (exists_congr fun y => ?_)
      rw [eval_rename]
      have hfun : (Sum.elim (fun i : Fin n => ((v i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ))
          ∘ Sum.map e id
          = Sum.elim (fun i : α => (((v ∘ e) i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ) := by
        funext i
        cases i <;> rfl
      rw [hfun]
    have hback := Dioph.reindex_dioph (S := {v : Fin n → ℕ | R (v ∘ e)}) α e.symm hFin
    refine Dioph.ext hback fun x => ?_
    simp only [Set.mem_ofPred_eq]
    rw [hcomp]

end Hilbert10
