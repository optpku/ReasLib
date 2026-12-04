/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FinitePointSequence
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Prerequisites for embedded resolution on surfaces

This module re-exports the blowup and closed point constructions used for sequences of point
blowups, the reduced closed subschemes attached to irreducible components, and the local
algebra for strict normal crossings divisors. Its other imports cover finite morphisms,
ideal sheaves on Noetherian schemes, normalization in the locally Noetherian setting,
and regular schemes.
-/

@[expose] public section

open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
