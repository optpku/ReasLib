/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Parasitic sheaves of modules on standard big sites

This module defines flat-objectwise vanishing for module sheaves on standard
big sites and provides its basic specification and transport API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u z

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

namespace IsParasiticOne

end IsParasiticOne

end SheafOfModules
