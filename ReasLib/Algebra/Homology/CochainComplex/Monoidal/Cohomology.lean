/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Differential
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MC

# Cohomology products induced by pairings of cochain complexes

A chain map out of a tensor complex has a canonical value on pairs of cocycles.  Descent from
cocycles to cohomology is recorded as a property of an explicit morphism: tensoring quotient maps
need not preserve epimorphisms in an arbitrary monoidal abelian category, so no choice or global
instance is introduced here.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex.CohomologyCup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
variable [MonoidalPreadditive C]
variable {K L H : CochainComplex C ℤ} [HasTensor K L]

end HomologicalComplex.CohomologyCup

end
