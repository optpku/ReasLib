/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Slice
public import ReasLib.CategoryTheory.Sites.Hypercovering.SheafDescent

/-!
# Slice hypercovering descent compatibility

The slice conversion and descent API are supplied by their mathematical owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open CategoryTheory.SemiRepresentableFamily
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [HasPullbacks C]
variable (J : GrothendieckTopology C) (X : C) 

variable (A : Type (max w u v + 1)) [Category.{max w u v} A]
variable [HasWeakSheafify (J.over X) A]

end CategoryTheory.Hypercovering
