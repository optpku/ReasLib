/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

noncomputable section

universe u v w x

namespace RingHom.Etale

/-- The normal-form invariant of an étale polynomial presentation is the least difference
`r - s` among finite generating families whose first `s` members form a maximal integral
prefix over the image of the polynomial algebra map. -/
noncomputable def normalForm
    {k : Type u} {A : Type v} {B : Type w} {C : Type x}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] {n : ℕ}
    (q : MvPolynomial (Fin n) k →ₐ[k] A)
    (phi : MvPolynomial (Fin n) k →ₐ[k] C)
    (tau : C ⧸ Ideal.map phi.toRingHom (RingHom.ker q.toRingHom) →ₐ[k] B) : ℕ :=
  let _ := tau
  sInf {d : ℕ |
    ∃ (r s : ℕ) (y : Fin r → C) (hs : s ≤ r),
      Algebra.adjoin k (Set.range phi ∪ Set.range y) = ⊤ ∧
      (∀ i : Fin s,
        phi.toRingHom.IsIntegralElem (y (Fin.castLE hs i))) ∧
      (∀ (t : ℕ) (ht : t ≤ r), s < t →
        ¬ ∀ i : Fin t,
          phi.toRingHom.IsIntegralElem (y (Fin.castLE ht i))) ∧
      d = r - s}

end RingHom.Etale
