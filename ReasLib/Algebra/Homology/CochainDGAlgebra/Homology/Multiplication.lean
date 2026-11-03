/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology

/-!
# Multiplication on cohomology of a cochain DGA

This leaf owns the graded multiplication and its functoriality for every cohomological degree.
The degree-zero ring and algebra instances live in `HomologyZero.lean`, which imports this more
general layer.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Hom

variable {A B C : CochainDGAlgebra.{u, v} R}

end Hom

end CochainDGAlgebra
