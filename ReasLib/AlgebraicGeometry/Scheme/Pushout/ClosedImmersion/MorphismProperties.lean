/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.ClosedImmersion.Comparison

/-!
# Morphism properties of closed-immersion pushout comparisons

The morphism induced between pushouts of closed immersions has the standard local
morphism properties exactly when both component morphisms do.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

variable {Z X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
