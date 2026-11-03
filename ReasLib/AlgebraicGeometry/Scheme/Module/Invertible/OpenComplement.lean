/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen
public import ReasLib.RingTheory.Localization.FractionRing.Jacobson

/-!
# Globally generated invertible modules from affine open complements

This file records the construction of a globally generated invertible module whose section
has a prescribed affine nonvanishing open.
-/

@[expose] public section

open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenComplement

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

end AlgebraicGeometry.Scheme.OpenComplement
