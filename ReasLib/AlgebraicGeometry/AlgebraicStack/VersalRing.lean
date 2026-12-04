/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Residue
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypeOver

/-!
# Background for versal rings of algebraic stacks

This module re-exports the residue-field maps for complete local algebras over
a scheme and the theory of versal formal objects over schemes. It also brings
in the field-valued point and finite-type modules for algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

namespace StageOneMarking

end StageOneMarking

namespace IsVersalRing

end IsVersalRing

end AlgebraicGeometry.AlgebraicStack
