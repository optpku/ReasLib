/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Etale.Depth
public import ReasLib.RingTheory.KrullDimension.Etale

/-!
# Cohen-Macaulay modules and étale maps

This module re-exports the local and primewise Cohen-Macaulay conditions for
modules. It also brings together the imports for comparing depth under flat
local maps and local Krull dimension under étale maps.
-/

@[expose] public section

namespace RingHom.Etale

universe u v

end RingHom.Etale
