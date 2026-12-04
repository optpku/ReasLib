/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure

/-!
# Finite sequences of point blowups

This module brings together the blowup construction and the closed subscheme
associated to the closure of a point. These are the ingredients for iterating
blowups whose centers are points on successive schemes.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace PointBlowupSequence

end PointBlowupSequence

end AlgebraicGeometry.Scheme
