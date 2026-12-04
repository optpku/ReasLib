/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.DirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.DirectImage

/-!
# Direct images, adequacy, and parasitic modules

This module gathers the direct-image infrastructure for adequate and
parasitic module sheaves on standard big sites. The parasitic condition is
vanishing on objects flat over the base scheme. The imports cover this
condition for both ordinary and higher direct images.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace SheafOfModules.IsAdequateWith

variable {S T : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.IsAdequateWith
