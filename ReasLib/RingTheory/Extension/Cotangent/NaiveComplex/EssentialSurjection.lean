/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison

/-!
# Essential square-zero surjections

A non-surjective `H⁻¹(ξ ⊗^L k)` produces a square-zero residue extension of
`A` over `Λ` along which `ξ` becomes zero on naive cotangent complexes.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory
open scoped NaiveCotangent

universe u

noncomputable section

namespace Algebra.NaiveCotangent

variable {Λ A k : Type u} [CommRing Λ] [CommRing A] [Field k]
variable [Algebra Λ A] [Algebra A k]

end Algebra.NaiveCotangent
