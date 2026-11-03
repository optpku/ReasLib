/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Lifting
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/- Exercise 111.30.11 (1): homotopy lifting of a cochain map into a bounded-below complex of
filtered injectives along a filtered quasi-isomorphism. -/

/- Exercise 111.30.11 (2): strict commuting lift when the filtered quasi-isomorphism is a
strict monomorphism in every degree. -/

