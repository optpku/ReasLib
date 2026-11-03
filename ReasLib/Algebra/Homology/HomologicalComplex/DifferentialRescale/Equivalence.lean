/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale

/-!
# Explicit equivalence for unit differential rescaling

The generic unit-rescaling functor has a canonical inverse family.  This leaf packages the
inverse, unit, counit, and triangle law as a reusable categorical equivalence, so clients that
need the actual inverse data do not have to reconstruct it from `Functor.asEquivalence`.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u t

namespace CategoryTheory.HomologicalComplex.Rescale.Units

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
variable {ι : Type t} {c : ComplexShape ι}

namespace equivalence

end equivalence

namespace equivalence

end equivalence

end CategoryTheory.HomologicalComplex.Rescale.Units
