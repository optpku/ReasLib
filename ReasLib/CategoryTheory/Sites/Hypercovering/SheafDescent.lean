/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Slice
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.SheafDescent
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Sheaf descent along a hypercovering of an object

Sheaves of sets and of abelian groups on a slice site are equivalent to cartesian
sheaves on the total site of a hypercovering of the sliced object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiRepresentableFamily
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [HasPullbacks C]
variable (J : GrothendieckTopology C) (X : C) 
variable [HasWeakSheafify (J.over X) (Type (max w u v))]

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{max w u v}]

end CategoryTheory.Hypercovering
