/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy-category characterization of K-injective complexes

This leaf exposes the homotopy-category zero-morphism form of Mathlib's canonical
`CochainComplex.IsKInjective` class without introducing a local name for the quotient functor.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

universe v u

namespace CochainComplex.IsKInjective

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKInjective
