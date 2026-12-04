/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Coherent modules and principal opens

This module re-exports coherence on locally Noetherian schemes and the
scheme module sheaf API, including the construction of a quasi-coherent
sheaf from a module on an affine scheme. These are the ingredients for
working with coherent modules on principal opens, where restriction of
an associated sheaf corresponds to localization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Opens

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
