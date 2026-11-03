/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Category.DifferentialGraded.Representable
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensoring with an Object from its Endomorphism Algebra

This file records the reusable existence theorem for the differential graded functor obtained
by tensoring modules over the endomorphism algebra of a cochain complex with that complex.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory

namespace CochainComplex.Endomorphism

variable {C : Type u} [Category.{v} C] [Abelian C] [HasColimits C]

end CochainComplex.Endomorphism
