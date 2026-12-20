/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Map
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.Lattice
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech complexes and finite-nonempty-limit-preserving precomposition

A functor which preserves finite nonempty limits carries the nonempty finite intersections
occurring in a Cech nerve to the corresponding intersections in the target.  This file records
the resulting canonical comparison before specializing it to inverse images of open subsets.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory.Limits Opposite

noncomputable section

universe w t v v' vA u u' uA

namespace CategoryTheory.Limits.FormalCoproduct

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

variable [HasFiniteProducts C] [HasFiniteProducts D]

variable {A : Type uA} [Category.{vA} A] [HasProducts.{w} A]

end CategoryTheory.Limits.FormalCoproduct

namespace CategoryTheory.Cech.Precomp

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
variable {A : Type uA} [Category.{vA} A] [HasProducts.{w} A] [Preadditive A]

/-- The source cosimplicial-object functor obtained by precomposing coefficients with a functor
preserving finite nonempty limits. -/
abbrev cosimplicialSource (L : C ⥤ D) (U : FormalCoproduct.{w} C) :
    (Dᵒᵖ ⥤ A) ⥤ CosimplicialObject A :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj L.op ⋙
    FormalCoproduct.cosimplicialObjectFunctor U.cech

end CategoryTheory.Cech.Precomp
