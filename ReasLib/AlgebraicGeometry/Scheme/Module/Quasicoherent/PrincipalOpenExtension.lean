/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Imports for extension from principal opens

This module re-exports sheaves of modules on schemes, their quasi-coherent
full subcategory, and the tilde construction that associates a sheaf to a
module over a ring on its spectrum.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Opens

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
