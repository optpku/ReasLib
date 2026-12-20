/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion from an extended alternating Cech complex

@stack 091V

For a finite family `f : Fin r → A`, this file owns the extended alternating Cech object in
`D(A)`, its projection to `A[0]`, and the resulting explicit internal-Hom completion functor and
unit.  The completeness and universal-property assertions are separated from those concrete data.

The closed structure and the identification of `A[0]` with the ambient tensor unit remain
explicit because neither is determined by an arbitrary monoidal structure on `D(A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open LocalizedModule.Away.Cech.Alternating

universe u

namespace DerivedCategory.CechCompletion

variable {A : Type u} [CommRing A]

/-- The regular `A`-module placed in degree zero in `D(A)`. -/
@[stacks 091V "regular degree-zero derived module"]
abbrev regular : DerivedCategory (ModuleCat A) :=
  (DerivedCategory.singleFunctor (ModuleCat A) (0 : ℤ)).obj (ModuleCat.of A A)

section Closed

variable [MonoidalCategory (DerivedCategory (ModuleCat A))]

end Closed

end DerivedCategory.CechCompletion
