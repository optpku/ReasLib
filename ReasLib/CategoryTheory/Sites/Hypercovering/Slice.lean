/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal

/-!
# Slice hypercovering conversion

A hypercovering of an object `X` gives a hypercovering of the terminal presheaf
on the slice site `J.over X`, with the original simplicial family.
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

end CategoryTheory.Hypercovering
