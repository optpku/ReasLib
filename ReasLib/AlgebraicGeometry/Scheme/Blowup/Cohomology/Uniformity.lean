/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Ideal-power quotients and cohomology of blowup twists

This module re-exports the quotients `M / I ^ n M` and their inverse system
alongside the twisting sheaves given by tensor powers of the exceptional ideal
of a blowup. It also provides the module structures on scheme cohomology over
the ring of global sections and, by restriction of scalars, over an affine base.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
