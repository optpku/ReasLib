/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyOpen.Locality

/-!
# Étale locality and universally open morphisms

This module re-exports the étale-local morphism-property API through its open
immersion module, together with the locality modules for universally open morphisms.
Universal openness requires the map on underlying spaces to be open after every
base change. The target locality import brings in affine and flat descent.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.UniversallyOpen

end AlgebraicGeometry.UniversallyOpen
