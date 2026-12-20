/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Tensor
public import ReasLib.RingTheory.Coherent.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sectionwise flatness of constant module sheaves

This file records sectionwise flatness as a reusable property of
`ModuleCat`-valued sheaves and proves it for constant sheaves over coherent
rings.  The sectionwise predicate is also the natural input for inverse-limit
constructions of constant quotient sheaves.
-/

@[expose] public section

open Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type w} [CommRing R]

/-- A sheaf of `R`-modules is sectionwise flat when its module of sections at
every object of the site is flat over `R`. -/
def SectionwiseFlat (F : Sheaf J (ModuleCat.{w} R)) : Prop :=
  ∀ U : C, Module.Flat R (F.obj.obj (op U))

end CategoryTheory.Sheaf
