/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.FlatModel
import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-complex view of relative-perfect models

The core criterion uses an explicitly bounded cochain complex.  This leaf gives the equivalent
`Compᵇ` presentation used by the source while keeping the underlying model API in `FlatModel`.

@stack 0DHV
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape
open scoped CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.IsPerfectOver

variable {A : Type u} [CommRing A]

/- Proof strategy: translate between `Compᵇ(ModuleCat A)` and an explicitly bounded cochain
complex using the bounded homotopy-category owner, rewrite the termwise conditions through
restriction of scalars, and apply `IsPerfectOver.iff_exists_flat_finitePresentation_model` in both
directions. -/

end CategoryTheory.DerivedCategory.IsPerfectOver
