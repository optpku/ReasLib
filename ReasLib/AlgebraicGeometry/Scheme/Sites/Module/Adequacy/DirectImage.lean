/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.UniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.InjectiveResolution
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback.Module

/-!
# Direct image and adequacy on standard big sites

This module re-exports the universe-lifting framework for adequate modules,
injective resolutions and higher direct images on standard big sites, and the
pullback adjunction for module sheaves on those sites. It also exposes
quasi-separatedness of scheme morphisms.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace SheafOfModules.IsAdequateWith

variable {S T : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.IsAdequateWith
