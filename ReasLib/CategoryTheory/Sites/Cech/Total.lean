/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total complexes of Cech complexes

@stack 07MB

This leaf owns the coefficient-independent row, double-complex, and total-complex composites
used by Cech comparison maps.  Product or Alexander--Whitney structure is deliberately kept in
separate leaves: these functors only package the canonical total-complex construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex HomologicalComplex₂

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech.Total

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [HasProducts A]
variable [HasZeroObject A] [HasCoproducts A]
variable {ι : Type w}

/-- The integer-indexed row Cech functor obtained by extending the ordinary Cech complex by zero.
-/
@[stacks 07MB "row Cech infrastructure for total cup-product constructions"]
abbrev rowCechFunctor (U : ι → C) :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℤ :=
  cechComplexFunctor U ⋙ ComplexShape.embeddingUpNat.extendFunctor A

end CategoryTheory.Cech.Total

end
