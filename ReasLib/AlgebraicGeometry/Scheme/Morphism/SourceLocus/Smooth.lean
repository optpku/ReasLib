/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic

/-!
# Smoothness at source points and the smooth site

This module re-exports smoothness at a point via compatible affine neighbourhoods,
along with the framework for source loci and for checking morphism properties
étale locally. It also re-exports the big smooth site, whose topology is generated
by jointly surjective families of smooth morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

namespace CategoryTheory.MorphismProperty

end CategoryTheory.MorphismProperty
