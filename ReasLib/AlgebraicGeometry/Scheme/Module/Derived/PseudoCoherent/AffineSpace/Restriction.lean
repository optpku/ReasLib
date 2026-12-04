/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.AffineSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherence on affine space and derived restriction

This module re-exports the imports for studying pseudo-coherence on affine
space, including relative pseudo-coherence and finite-type morphisms. It
also makes available the derived categories of modules on open subspaces
and the functors induced by restricting modules to those opens.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace RingedSpace
namespace ModuleDerived
namespace IsMPseudoCoherent

end IsMPseudoCoherent
end ModuleDerived
end RingedSpace
end AlgebraicGeometry
