/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.SquareZero.Obstruction

/-! The shared obstruction API used by the source-facing item. -/

@[expose] public section

universe u

#check (RingHom.SquareZeroExtension.extOneNaiveCotangent :
  (A B N : Type u) → [CommRing A] → [CommRing B] → [Algebra A B] →
    [AddCommGroup N] → [Module B N] → Type u)
#check (RingHom.SquareZeroExtension.liftPoly :
  ∀ {A₁' A₁ B₁ : Type u} [CommRing A₁'] [CommRing A₁]
    (π : A₁' →+* A₁) [π.IsSquareZeroExtension],
    MvPolynomial B₁ A₁ → MvPolynomial B₁ A₁')

