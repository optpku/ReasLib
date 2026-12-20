/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource

/-!
# Small étale pullback and direct image for local Hom

For a scheme morphism `f : X ⟶ Y`, base change of étale objects induces
pullback of sheaves of `R`-modules from `Y` to `X`. Precomposition along
the same site functor gives direct image from `X` to `Y` for sheaves of
modules over a ring `S`. These are the sheaf functors used in the local
Hom comparison.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomDirectImage
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [X.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R, (smallEtalePullback f).op.HasLeftKanExtension F]
variable (B : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))

abbrev pullback := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} R)
  Y.smallEtaleTopology X.smallEtaleTopology

def pushforward (S : Type (u + 1)) [Ring S] :=
  (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
    Y.smallEtaleTopology X.smallEtaleTopology

end LocalHomDirectImage
