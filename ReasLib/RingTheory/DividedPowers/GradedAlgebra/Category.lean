/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Basic
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra

/-!
# Nonnegative graded algebras with divided powers

This file bundles nonnegative graded algebras carrying divided powers, defines their
structure-preserving morphisms, and provides the category and its forgetful functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]
variable {A B C : NonnegGradedAlgebra.{u, v} R}

namespace DividedPowers

namespace Hom

end Hom

end DividedPowers

end NonnegGradedAlgebra

namespace DividedPowerGradedAlgebra

variable {R : Type u} [CommRing R]

end DividedPowerGradedAlgebra

namespace DividedPowerGradedAlgebra

namespace Implementation

end Implementation

end DividedPowerGradedAlgebra

