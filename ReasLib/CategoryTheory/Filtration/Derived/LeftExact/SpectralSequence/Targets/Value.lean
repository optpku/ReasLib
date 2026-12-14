/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.PointwiseValue
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Targets.Complex
public import ReasLib.CategoryTheory.Filtration.LeftExact
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise right-derived values of finite filtered complexes

The graded-piece and underlying bounded-below derived values are functors of the source filtered
complex.  Their object and map abbreviations are retained as computation-oriented views.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace GradedPiece

end GradedPiece

namespace Underlying

end Underlying

namespace GradedPiece

end GradedPiece

namespace Underlying

end Underlying

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence
