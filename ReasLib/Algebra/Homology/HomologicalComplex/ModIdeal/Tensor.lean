/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor models for complexes modulo an ideal

This leaf records the canonical chain-level comparison between tensoring a complex by a
quotient ring and reducing the complex termwise modulo the ideal.  The derived category only
uses the resulting map as a model comparison; no flatness assertion is made here.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u w

namespace HomologicalComplex.ModIdeal

variable {A : Type u} [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

/-- Tag 00DV: the tensor-complex model of a termwise quotient complex. -/
@[stacks 00DV "tensor-complex model for an ideal quotient"]
abbrev tensorQuotientComplex (I : Ideal A)
    (K : HomologicalComplex (ModuleCat A) c) :
    HomologicalComplex (ModuleCat A) c :=
  ModuleCat.ExtendScalars.tensorComplex (S := A ⧸ I) K

/-- The degreewise right-tensor model `K ⊗ (A ⧸ I)` of a termwise quotient complex. -/
@[stacks 00DV "right-tensor model for an ideal quotient"]
abbrev tensorRightQuotientComplex (I : Ideal A)
    (K : HomologicalComplex (ModuleCat A) c) :
    HomologicalComplex (ModuleCat A) c :=
  ((tensorRight (ModuleCat.of A (A ⧸ I))).mapHomologicalComplex c).obj K

end HomologicalComplex.ModIdeal
