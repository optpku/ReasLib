/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Quotient.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Imports for residual ideal length on blowups

This module gathers the imports for module length over local rings, stalks of
quotient structure sheaves, and supports of module sheaves. It also brings
in the exceptional ideal of a blowup and the module structure on scheme
cohomology over the ring of global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
  AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
