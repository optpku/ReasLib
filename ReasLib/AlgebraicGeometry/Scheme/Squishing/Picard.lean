/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Squishing.TangentVector

/-!
# Picard pullback and tangent-vector squishing

This module re-exports pullback on Picard groups, properness of scheme
morphisms, and the tangent-vector squishing interface. The latter includes
the additivity of the logarithmic derivative on dual-number units, which
takes products of units to sums in the base field.
-/

@[expose] public section

open CategoryTheory TopCat
open scoped AlgebraicGeometry DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
