/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid

/-!
# Functoriality of the stupid filtration

The stupid filtration is canonical in a cochain complex.  This file supplies
the missing map and functor API, with the underlying cochain map left
unchanged in every degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Stupid

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.CochainComplex.Stupid
