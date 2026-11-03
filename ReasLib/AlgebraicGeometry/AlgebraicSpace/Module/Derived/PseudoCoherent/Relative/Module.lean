/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Relative

/-!
# Relative pseudo-coherence of modules on algebraic spaces

An `𝒪_X`-module is `m`-pseudo-coherent relative to `Y` when its degree-zero
derived realization is `m`-pseudo-coherent relative to `Y`. These predicates
are defined for arbitrary modules and in particular apply to quasi-coherent
modules through their degree-zero objects with quasi-coherent cohomology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
