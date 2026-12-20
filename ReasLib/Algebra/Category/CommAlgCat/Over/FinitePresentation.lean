/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic

/-!
# Finitely presented commutative algebras over a target

This leaf specializes the generic selected-over-object colimit API to
finitely presented commutative algebras over a fixed target algebra.

@stack 0BUF
@stack 07C3
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v

namespace CommAlgCat.Over.FinitePresentation

/-- The object property on `Over (CommAlgCat.of R A)` selecting the algebras
that are finitely presented over `R`. -/
@[stacks 0BUF "finitely presented algebras over a target"]
abbrev property (R : Type u) [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] :
    ObjectProperty (CategoryTheory.Over (CommAlgCat.of R A)) :=
  fun B => Algebra.FinitePresentation R B.left

/-- The category of finitely presented `R`-algebras equipped with a map to
the target algebra `A`. -/
@[stacks 0BUF "finitely presented algebras over a target"]
abbrev category (R : Type u) [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] :=
  (property R A).FullSubcategory

/-- The diagram of finitely presented `R`-algebras over `A`, after forgetting
their maps to `A`. -/
@[stacks 0BUF "finitely presented algebras over a target"]
abbrev diagram (R : Type u) [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] :=
  CategoryTheory.ObjectProperty.Over.forgetDiagram (property R A)

/-- The canonical cocone from finitely presented `R`-algebras over `A` to
the target algebra `A`. -/
@[stacks 0BUF "finitely presented algebras over a target"]
abbrev cocone (R : Type u) [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] :=
  CategoryTheory.ObjectProperty.Over.forgetCocone (property R A)

end CommAlgCat.Over.FinitePresentation
