/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AdequateCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Sheaf

/-!
# Adequate and parasitic module sheaves on standard big sites

This module re-exports the category of adequate module sheaves and the theory of
parasitic module sheaves on standard big sites of schemes. The parasitic condition
is vanishing on objects flat over the base scheme.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules.Adeq

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.Adeq
