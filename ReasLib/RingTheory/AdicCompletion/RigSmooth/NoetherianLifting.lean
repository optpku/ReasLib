/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.AssociatedGraded
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting maps into Noetherian complete algebras

Annihilation of the completed naive cotangent Ext¹ gives lifts of residue
algebra maps up to a precision controlled by associated-graded invariants.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry.IsBlowup

namespace Algebra.NaiveCotangent.Adic

end Algebra.NaiveCotangent.Adic
