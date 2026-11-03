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

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace SheafOfModules.IsAdequateWith

variable {S T : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.IsAdequateWith
