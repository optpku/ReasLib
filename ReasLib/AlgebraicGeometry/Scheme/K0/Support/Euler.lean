/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Support
public import ReasLib.AlgebraicGeometry.Scheme.K0.CoherentSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.CategoryTheory.Pretriangulated.K0.Universal

/-!
# Euler classes of perfect complexes with support

This file defines the supported coherent Euler class of a perfect complex whose cohomology
is set-theoretically supported on a prescribed subset, together with the induced homomorphism
between the corresponding Grothendieck groups.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

variable (X : Scheme.{u}) [IsLocallyNoetherian X] (T : Set X)

end AlgebraicGeometry.Scheme.K0WithSupport
