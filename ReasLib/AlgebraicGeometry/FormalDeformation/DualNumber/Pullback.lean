/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.MvRatFunc.Frobenius
public import ReasLib.RingTheory.DualNumber.Derivation
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Derivation

/-!
# Derivation sections and a nonsurjective dual-number pullback

Relative derivations give residue-compatible morphisms into dual numbers.
A rational-function partial derivative yields a pullback whose first projection
does not surject onto the residue field.
-/

@[expose] public section

open CategoryTheory TrivSqZeroExt
open scoped DualNumber

universe u

namespace ArtinianLocalAlgCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

open MvRatFunc.Frobenius

end ArtinianLocalAlgCat
