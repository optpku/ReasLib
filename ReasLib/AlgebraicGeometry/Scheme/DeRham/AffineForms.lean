/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham

/-!
# Relative de Rham forms on ringed spaces and scheme limits

This module re-exports scheme limits and the relative de Rham construction for morphisms
of ringed spaces. The relative differential forms and their de Rham complex are defined
over the inverse image of the base structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AbsoluteDeRham

end AbsoluteDeRham

