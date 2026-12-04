/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFiniteType

/-!
# Étale locality of locally finite type morphisms

This module collects imports for studying whether a morphism of schemes
is locally of finite type after passing to covers of its source or target.
It brings together the source-locality and target-descent modules for
local finite type with the étale-locality imports for open immersions.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyOfFiniteType

end AlgebraicGeometry.LocallyOfFiniteType
