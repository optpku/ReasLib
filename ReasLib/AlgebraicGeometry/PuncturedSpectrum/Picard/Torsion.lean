/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.RingTheory.Depth
public import Mathlib.GroupTheory.Torsion

/-!
# Picard torsion on punctured spectra

This module re-exports punctured spectra, pullback on Picard groups, module
depth, and group torsion. In the Picard group, torsion means that a positive
tensor power of a line bundle is isomorphic to the trivial line bundle.
-/

@[expose] public section

open AlgebraicGeometry.Scheme CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
