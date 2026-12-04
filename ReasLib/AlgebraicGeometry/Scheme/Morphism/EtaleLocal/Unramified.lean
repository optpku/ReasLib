/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Unramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Locality

/-!
# Étale locality and unramified morphisms

This module re-exports locality results for unramified and G-unramified
morphisms, including étale locality on the source and fpqc locality on the
target. It also makes available the framework for checking morphism properties
on étale neighborhoods of both source and target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified

namespace AlgebraicGeometry.GUnramified

end AlgebraicGeometry.GUnramified
