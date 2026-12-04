/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Locality

/-!
# Étale locality and quasi-finite morphisms

This module re-exports the étale-locality framework for properties of scheme
morphisms, including its application to open immersions. It also gathers the
locality results for quasi-finite morphisms, including locality on the target,
where the property can be checked over an open cover of the target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiniteType

end AlgebraicGeometry.Scheme.Hom.FiniteType
