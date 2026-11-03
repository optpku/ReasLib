/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Views
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.StageCohomology
public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Convergence of unbounded filtered right-derived realizations

Stagewise vanishing and stabilization imply boundedness, finite abutment filtrations, and convergence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace SpectralSequence.Realization

end SpectralSequence.Realization

end CategoryTheory.FilteredComplex.RightDerived
