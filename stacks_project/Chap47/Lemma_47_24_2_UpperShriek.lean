/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek

variable {R A : Type u} [CommRing R] [CommRing A]

#check (Presentation : (R →+* A) → Type u)

#check (Presentation.ofSurjection :
  (f : R →+* A) → (n : ℕ) → (g : MvPolynomial (Fin n) R →+* A) →
    g.comp MvPolynomial.C = f → Function.Surjective g → Presentation f)

end CategoryTheory.ModuleCat.UpperShriek
