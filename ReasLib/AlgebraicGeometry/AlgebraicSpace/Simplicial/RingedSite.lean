/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasRinged
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfComparison

/-!
# Ringed total sites of a simplicial algebraic space

The structure sheaves `𝒪_U` on `U_spaces,étale` and `𝒪_big,total` on
`(Spaces/U)_{fppf,total}` are the global-sections sheaves `V ↦ Γ(V, 𝒪_V)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.Atlas
open CategoryTheory.SimplicialObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
