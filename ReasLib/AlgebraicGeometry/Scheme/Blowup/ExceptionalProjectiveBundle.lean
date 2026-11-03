/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Exceptional divisors as projective bundles

This file gives the canonical map from the exceptional divisor of a blowup to the center,
the induced quotient of the pulled-back conormal sheaf, and its comparison with a chosen
projective-bundle representation.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

variable {X X' : Scheme.{u}}

variable {P : Scheme.{u}}

end AlgebraicGeometry.IsBlowup
