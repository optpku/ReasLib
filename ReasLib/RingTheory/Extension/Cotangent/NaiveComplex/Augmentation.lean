/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Embedding.Extend

/-! # Augmentations of naive cotangent complexes -/

@[expose] public section

open CategoryTheory
open DerivedCategory HomologicalComplex ComplexShape

noncomputable section

universe u v

namespace Algebra.Extension.NaiveCotangent

end Algebra.Extension.NaiveCotangent

namespace Algebra.NaiveCotangent

variable {Λ A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]

end Algebra.NaiveCotangent
