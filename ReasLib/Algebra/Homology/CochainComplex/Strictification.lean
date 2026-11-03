/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Homology.CochainComplex.Admissible

@[expose] public section

/-!
# Strictifying Homotopy-Commutative Squares of Cochain Complexes

The two strictification statements here are parameterized only by the
degreewise splitting hypothesis.  The admissibility variants then specialize
them to the canonical functor which forgets cochain differentials.
-/

open CategoryTheory ComplexShape HomologicalComplex HomotopyCategory

universe u v

namespace CochainComplex

section

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B D E : CochainComplex C ℤ}

section HomotopyCategoryView

end HomotopyCategoryView

end

end CochainComplex
