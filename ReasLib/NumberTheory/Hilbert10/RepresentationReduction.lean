/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeRepresents
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeSpecialization
public import Mathlib.Computability.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial representations and many-one reductions

A polynomial representation of a finite-arity natural-number relation gives a computable
many-one reduction to natural solvability of polynomial codes. The representing code is
fixed within the proposition, and the reduction specializes its input variables.
-/

@[expose] public section

namespace Hilbert10

open PolynomialCode MvPolynomial

/-- A relation on `Fin n`-tuples represented by some integer polynomial many-one reduces to
`NatSolvable`. The representing polynomial is fixed by existential elimination within the
proposition; no uniform data-valued extractor is required. -/
theorem representsNat_manyOneReducible_natSolvable' {n : ℕ} {R : (Fin n → ℕ) → Prop}
    (h : ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ), RepresentsNat p R) :
    R ≤₀ NatSolvable := by
  obtain ⟨m, p, hp⟩ := h
  obtain ⟨q, harity, hq⟩ := exists_code_representsNat hp
  refine ⟨fun x => q.instantiate (List.ofFn x),
    computable₂_instantiate.comp (Computable.const q) primrec_ofFn.to_comp, fun x => ?_⟩
  have harity' : (q.instantiate (List.ofFn x)).arity ≤ m := by
    refine le_trans (arity_instantiate q (List.ofFn x)) ?_
    simp only [List.length_ofFn]
    omega
  rw [hq x, hasNatRoot_iff_fin_of_arity_le harity']
  exact exists_congr fun y => by rw [eval_instantiate]

/-- A unary natural-number relation represented by an integer polynomial many-one reduces
to `NatSolvable`, by specializing the finite-arity reduction to constant singleton tuples. -/
theorem representsNat_manyOneReducible_natSolvable {R : ℕ → Prop}
    (h : ∃ (m : ℕ) (p : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      RepresentsNat p fun v : Fin 1 → ℕ => R (v 0)) :
    R ≤₀ NatSolvable := by
  obtain ⟨f, hf, hfR⟩ := representsNat_manyOneReducible_natSolvable' h
  have hconst : Primrec fun a : ℕ => (fun _ : Fin 1 => a) :=
    Primrec.fin_curry.mpr (show Primrec₂ fun (a : ℕ) (_ : Fin 1) => a from Primrec.fst)
  exact ⟨fun a => f fun _ => a, hf.comp hconst.to_comp, fun a => hfR fun _ => a⟩

/-- Being a sum of two squares is represented by `x₀ - y₀² - y₁²`. -/
theorem representsNat_sumTwoSquares :
    RepresentsNat (X (Sum.inl 0) - X (Sum.inr 0) ^ 2 - X (Sum.inr 1) ^ 2 :
        MvPolynomial (Fin 1 ⊕ Fin 2) ℤ)
      (fun v : Fin 1 → ℕ => ∃ a b : ℕ, v 0 = a ^ 2 + b ^ 2) := by
  intro v
  simp only [map_sub, map_pow, eval_X]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨![a, b], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl,
      Sum.elim_inr, hab]
    push_cast
    ring
  · rintro ⟨y, hy⟩
    refine ⟨y 0, y 1, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at hy
    have : ((v 0 : ℕ) : ℤ) = ((y 0 ^ 2 + y 1 ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- Being a sum of two natural squares many-one reduces to Hilbert's tenth problem over
the naturals. -/
theorem sumTwoSquares_manyOneReducible_natSolvable :
    (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2) ≤₀ NatSolvable :=
  representsNat_manyOneReducible_natSolvable ⟨2, _, representsNat_sumTwoSquares⟩


end Hilbert10
