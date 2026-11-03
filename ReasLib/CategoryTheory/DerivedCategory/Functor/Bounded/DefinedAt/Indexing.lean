/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Projection
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded and unbounded derived indexing diagrams

The bounded-below and bounded-above localization-comma diagrams become the corresponding
unbounded diagrams after applying the canonical bounded derived inclusion.  These comparisons
specialize the neutral localizer-morphism projection API and hide all associators and
whiskerings from downstream derived-functor arguments.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace RightDerived.Value

namespace boundedBelowDiagramIso

end boundedBelowDiagramIso

end RightDerived.Value

namespace LeftDerived.Value

namespace boundedAboveDiagramIso

end boundedAboveDiagramIso

end LeftDerived.Value

end CategoryTheory.Functor
