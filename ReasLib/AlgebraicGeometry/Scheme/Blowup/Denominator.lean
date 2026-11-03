/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Difference
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator.Locus

/-!
# Blowups of denominator ideals

Blowing up the denominator ideal of a regular meromorphic section is
admissible over its regularity locus and resolves the section as a difference
of effective Cartier divisors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup

variable {X : Scheme.{u}} {I : X.IdealSheafData}

end AlgebraicGeometry.Blowup
