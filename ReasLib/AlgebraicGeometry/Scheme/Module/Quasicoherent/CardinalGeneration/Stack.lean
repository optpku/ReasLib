/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.CategoryTheory.Fibered.Stack.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Stack prerequisites for cardinal-bounded quasi-coherent modules

This module re-exports fpqc descent and pullback infrastructure for
quasi-coherent modules together with cardinal bounds on local generating
families. It also exports the stack condition for fibered categories, expressed
through descent for the associated fiber pseudofunctor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
