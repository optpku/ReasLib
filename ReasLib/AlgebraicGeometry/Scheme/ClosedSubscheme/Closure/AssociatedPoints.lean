/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints

/-!
# Scheme-theoretic closure and embedded points

This module re-exports the scheme-theoretic closure of an open subscheme, defined by the
kernel of its inclusion, and embedded associated points of the structure sheaf. It also
exports the locally Noetherian scheme API and tools for stating lists of equivalent
conditions.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open TopologicalSpace

universe u

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
