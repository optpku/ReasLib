/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf

/-!
# Sheaf conditions for sections of pullback modules

This module re-exports the presheaf sending a scheme over `S` to the global
sections of the pulled-back module. It also collects the theory of quasi-coherent
module sheaves and sheaf conditions for finite affine families in the standard
topologies on schemes over `S`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.PullbackSections

end AlgebraicGeometry.Scheme.Modules.PullbackSections
