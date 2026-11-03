/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.RestrictScalars.Map
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.Embedding.Functor

/-! # Derived change of target for naive cotangent complexes -/

@[expose] public section

open CategoryTheory
open DerivedCategory HomologicalComplex ComplexShape

noncomputable section

universe u

namespace Algebra.NaiveCotangent

open Algebra.Generators

variable {Λ A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
variable {B : Type u} [CommRing B] [Algebra Λ B]

end Algebra.NaiveCotangent
