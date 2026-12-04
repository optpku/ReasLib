/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback.Module

/-!
# Pullback and affine evaluation for adequate modules

This module re-exports affine evaluation for module sheaves and the adjunction
for pulling back modules along canonical morphisms of standard big ringed sites.
Together these imports provide the setting for studying adequacy under pullback.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S T : Scheme.{u}} {τ : StandardTopology}

namespace IsAdequate

end IsAdequate

end SheafOfModules
