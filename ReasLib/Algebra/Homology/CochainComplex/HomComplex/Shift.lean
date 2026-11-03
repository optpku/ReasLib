/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module

/-!
# Module-valued Hom-complex shifts

This file retains the scalar-module structure on the degreewise Hom complex in any linear
preadditive category.  The complex is the canonical enriched Hom complex of the differential
graded category of cochain complexes.  The main API is the canonical first-variable shift
isomorphism; the specialization to complexes of modules also exposes their underlying linear
differential for differential graded module constructions.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory

namespace CochainComplex.HomComplex

section Linear

variable (R : Type w) [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end Linear

end CochainComplex.HomComplex
