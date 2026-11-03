/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import ReasLib.AlgebraicGeometry.RelativeCycle
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting

/-!
# Weightings attached to relative zero-cycles

Fibrewise zero-cycles determine integer-valued functions by multiplying each
coefficient by the inseparable residue-field degree. Relative zero-cycles give
weightings, and on a quasi-compact source every weighting has a positive multiple
of this form, with a prime-power multiple in prime characteristic.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
