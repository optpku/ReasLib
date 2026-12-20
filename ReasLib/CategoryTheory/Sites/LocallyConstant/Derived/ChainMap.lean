/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local chain-map representatives for constant derived sheaves

The pointwise and cover-wise predicates are separated so later arguments can reuse a chosen local
representative without reopening the cover existential.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.DerivedRestriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [Ring Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]
variable [Abelian (Sheaf J (ModuleCat.{w} Λ))]
variable [∀ U : C, Abelian (Sheaf (J.over U) (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf J (ModuleCat.{w} Λ))]
variable [∀ U : C, HasDerivedCategory (Sheaf (J.over U) (ModuleCat.{w} Λ))]
variable [∀ U : C, (J.overPullback (ModuleCat.{w} Λ) U).Additive]
variable [∀ U : C, PreservesFiniteLimits (J.overPullback (ModuleCat.{w} Λ) U)]
variable [∀ U : C, PreservesFiniteColimits (J.overPullback (ModuleCat.{w} Λ) U)]

/-- The derived sheaf object represented by a cochain complex. -/
abbrev ofComplex (L : CochainComplex (Sheaf J (ModuleCat.{w} Λ)) ℤ) :
    DerivedCategory (Sheaf J (ModuleCat.{w} Λ)) :=
  DerivedCategory.Q.obj L

end CategoryTheory.Sheaf.DerivedRestriction
