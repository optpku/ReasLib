/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Total
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison.Resolution
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Targets.Abutment
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Total canonical comparisons for finite filtered right-derived models

The canonical homology comparisons attached to individual strict filtered-injective resolutions
assemble into natural isomorphisms on the total resolution category.  Separate graded-piece and
underlying interfaces expose their source and target functors, object and morphism computations,
components, and forward and inverse naturality.
-/

@[expose] public section

open CategoryTheory ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace GradedPiece.Homology

end GradedPiece.Homology

namespace Underlying.Homology

end Underlying.Homology

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model
