/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.Index
import StacksCheckRecall

/-!
# Projective clutching over the equal-endpoint algebra

@stack 00JG
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

end

