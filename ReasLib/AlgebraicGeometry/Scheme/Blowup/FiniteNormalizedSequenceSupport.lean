/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalizedSequence
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure

/-!
# Imports for finite normalized blowup sequences

This module re-exports the normalized blowup sequence interface and the reduced
induced scheme structure on the closure of a point. The latter includes the
closed immersion into the ambient scheme and the maps induced by scheme
morphisms.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.NormalizedBlowupSequence

end AlgebraicGeometry.Scheme.NormalizedBlowupSequence
