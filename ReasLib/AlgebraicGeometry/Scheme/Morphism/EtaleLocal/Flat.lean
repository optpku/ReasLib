/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Flat

/-!
# Étale locality and flatness

This module re-exports the framework for testing morphism properties on
étale neighborhoods of the source and target. It also exports flatness
descent and the affine descent framework for checking morphism properties
locally on the source and target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Flat

end AlgebraicGeometry.Flat
