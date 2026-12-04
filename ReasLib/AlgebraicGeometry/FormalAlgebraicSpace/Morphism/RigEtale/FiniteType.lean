/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType

/-!
# Rig-étale and finite-type morphisms of formal algebraic spaces

This module re-exports the modules for rig-étale morphisms of locally Noetherian
formal algebraic spaces and for finite-type and locally finite-type morphisms.
The finite-type framework uses algebraic-space pullbacks along scheme sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigEtale

end AlgebraicGeometry.FormalAlgebraicSpace.RigEtale
