/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.LocalAtSource

/-!
# Étale locality and smoothness

This module re-exports the étale-local morphism-property API through its open
immersion module, together with modules on locality of smoothness. The smoothness
imports cover locality on the target and descent on the source for smooth covers.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Smooth

end AlgebraicGeometry.Smooth
