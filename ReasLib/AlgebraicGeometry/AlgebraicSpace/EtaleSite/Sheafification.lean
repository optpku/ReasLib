/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-! Sheafification computed on the small étale site of each actual scheme chart.
The coefficient universe is unchanged. All section data comes from Mathlib's
scheme-site sheafification, whose small affine basis is constructed explicitly. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u a v

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Sheafification
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- Compose a scheme étale over a chart with that chart. -/
def chartOver (U : smallEtaleSite X) (V : U.left.left.Etale) : Over S :=
  Over.mk (V.hom ≫ U.left.hom)

/-- The scheme map from a local étale chart to its base chart. -/
def chartProjection (U : smallEtaleSite X) (V : U.left.left.Etale) :
    chartOver U V ⟶ U.left := Over.homMk V.hom rfl

variable (A : Type a) [Category.{v} A]
variable [∀ (U : smallEtaleSite X), HasWeakSheafify U.left.left.smallEtaleTopology A]

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Sheafification
