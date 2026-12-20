/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Self-extensions and first group cohomology -/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Rep

/-- Representations admit derived Ext groups in the standard universe. -/
instance instHasExt (k Γ : Type u) [Field k] [Group Γ] : HasExt.{u + 1} (Rep.{u} k Γ) :=
  HasExt.standard (Rep.{u} k Γ)

end Rep

namespace groupCohomology

end groupCohomology
