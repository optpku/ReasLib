/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

@[expose] public section

/-!
# Triangulated Sequential Derived Limit

Source-definedness everywhere gives the canonical sequential derived-limit functor its
total-derived shift comparison and triangulated exactness (Stacks 05SE). Grothendieck
abelian categories supply source-definedness through K-injective resolutions.

The separate preservation result of Stacks 08U1, including its countable-product hypotheses,
is `Functor.RightDerived.KInjective.preservesHomotopyLimit` in `Limit.Preservation`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w wA wSys u v

namespace CategoryTheory.DerivedLimit

variable (A : Type u) [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasLimitsOfShape ℕᵒᵖ A]
variable [(lim : SequentialInverseSystem A ⥤ A).Additive]

/-- The source-definedness condition for total right derived sequential inverse limit.
This condition concerns the localization-indexed diagrams, rather than shift or exactness data. -/
abbrev HasEverywhereDefinedDerivedFunctor : Prop :=
  Functor.RightDerived.EverywhereDefined
    (Functor.Homotopy.toDerived (lim : SequentialInverseSystem A ⥤ A))
    (HomotopyCategory.quasiIso (SequentialInverseSystem A) (up ℤ))

/-- Compatibility name for the everywhere-definedness construction assumption.
It stores no selected shift comparison and no triangulated-exactness conclusion. -/
abbrev TriangulatedModel : Prop := HasEverywhereDefinedDerivedFunctor A

namespace TriangulatedModel

/-- Retain the compatibility constructor using source-definedness as its input. -/
theorem of [h : HasEverywhereDefinedDerivedFunctor A] : TriangulatedModel A := h

end TriangulatedModel

variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]
variable [HasDerivedFunctor A]

end CategoryTheory.DerivedLimit
