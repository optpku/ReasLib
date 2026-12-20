/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor towers of positive ideal-power quotients

Applying `Tor_p^A(M, -)` to the positive ideal-power quotient system gives the
canonical tower whose stage `n` is `Tor_p^A(M, A / I^(n+1))`.

@stack 0EET
@stack 0911
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower

variable {A : Type u} [CommRing A]

/-- The sequential inverse system with stage `n` equal to
`Tor_p^A(M, A / I^(n+1))`. -/
@[stacks 0EET "positive ideal-power Tor system"]
abbrev torSystem (I : Ideal A) (M : ModuleCat A) (p : ℕ) :
    SequentialInverseSystem (ModuleCat A) :=
  Ideal.PowerQuotient.positiveSystem I (ModuleCat.of A A) ⋙
    (Tor (ModuleCat A) p).obj M

end CategoryTheory.DerivedCategory.IdealPower
