/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived

/-! # Homology maps of derived scalar extensions of naive cotangent morphisms -/

@[expose] public section

open CategoryTheory DerivedCategory

noncomputable section

universe u

namespace Algebra.NaiveCotangent

variable {Λ A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
variable {k : Type u} [Field k] [Algebra A k]

end Algebra.NaiveCotangent
