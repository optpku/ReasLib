/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSmooth
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigFlat

/-!
# Rig-smooth and rig-flat morphisms of formal algebraic spaces

This module re-exports the rig-smoothness and rig-flatness modules for
morphisms of locally Noetherian formal algebraic spaces. These modules
bring together the corresponding affine frameworks and the étale-local
infrastructure for formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigSmooth

end AlgebraicGeometry.FormalAlgebraicSpace.RigSmooth
