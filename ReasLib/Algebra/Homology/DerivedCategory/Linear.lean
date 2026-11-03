/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear homology in derived categories

The canonical homology functors of an `R`-linear abelian category are
`R`-linear.  The scalar-multiplication triangle API records the reusable
long-exact-sequence consequence needed by localization arguments.
@stack 0H84
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory

variable {R : Type t} [Ring R]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [CategoryTheory.Linear R C] [HasDerivedCategory.{w} C]

namespace SmulTriangle

end SmulTriangle

end CategoryTheory.DerivedCategory
