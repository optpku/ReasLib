/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fppf descent of equidimensional relative cycles

Equidimensionality of a relative cycle may be checked after base change along
an fppf covering of the base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
