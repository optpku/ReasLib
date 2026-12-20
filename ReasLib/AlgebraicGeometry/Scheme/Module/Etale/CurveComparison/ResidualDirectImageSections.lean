/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricCochainPullback

/-!
# Arithmetic direct image on small étale sites

For a morphism `j : X ⟶ P` of schemes over a field and a coefficient ring
`R`, `ResidualDirectImageSections.pushforward` sends sheaves of
`R`-modules on the small étale site of `X` to sheaves on that of `P`.
It is induced by the functor that pulls étale objects over `P` back along
`j`, so direct-image sections over an étale object are sections over
its pullback to `X`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ResidualDirectImageSections
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback g).op.HasLeftKanExtension F]
variable {X P : SchemeOverField k} (j : X ⟶ P)
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable [CompactSpace P.left] [QuasiSeparatedSpace P.left]

/-- Actual arithmetic direct image; no geometric base-change of j_* is assumed. -/
def pushforward := (smallEtalePullback j.left).sheafPushforwardContinuous
  (ModuleCat.{u + 1} R) P.left.smallEtaleTopology X.left.smallEtaleTopology

end ResidualDirectImageSections
