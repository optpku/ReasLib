/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap60.Remark_60_9_3_Functoriality
public import stacks_project.Chap60.Remark_60_8_5_Functoriality_Functor
public import ReasLib.AlgebraicGeometry.DividedPowers.Scheme.Pullback
public import stacks_project.Chap60.Definition_60_9_1
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Zariski.Small

noncomputable section

universe u

namespace HigherDirectImageContext

end HigherDirectImageContext

end
