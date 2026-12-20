/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sequential
public import ReasLib.CategoryTheory.InverseSystem.Cone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting a varying-ring module system to a cone vertex

A cone over a sequential system of commutative rings is precisely a compatible family of maps
from one fixed ring to every stage.  Restriction of scalars along its legs turns a varying-ring
module object into an ordinary sequential inverse system over the cone vertex.
@stack 091D
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem

/-! ### Fixed-vertex restriction -/

/-- The stage-`n` evaluation of a varying-ring module system, restricted to a cone vertex. -/
@[stacks 091D "cone-vertex restriction of a varying-ring evaluation"]
abbrev restrictEvaluation
    (F : SequentialInverseSystem CommRingCat.{u}) (s : Cone F) (n : ℕ) :
    ModuleSystem.{u, v} F ⥤ ModuleCat.{v} (s.pt : Type u) :=
  evaluation F n ⋙ ModuleCat.restrictScalars (s.stageMap n).hom

end CategoryTheory.SequentialInverseSystem

end
