/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage

/-!
# Glueing quasi-coherent modules on small étale sites of algebraic spaces

A quasi-coherent `𝒪_X`-module on `X_étale` determines a quasi-coherent `𝒪_U`-module
on `U_étale` for every object `U` of `X_étale`, together with module-pullback
transition isomorphisms along morphisms of `X_étale`. This module packages those
compatible quasi-coherent systems as a full subcategory of module glueing data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtaleQCohGlueing

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.SmallEtaleQCohGlueing
