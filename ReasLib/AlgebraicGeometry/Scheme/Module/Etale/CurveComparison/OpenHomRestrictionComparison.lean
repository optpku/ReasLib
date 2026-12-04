/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero

/-!
# The site projection for étale restriction along an open immersion

For an open immersion `j : X ⟶ Y` and an étale object `V` over `Y`,
`siteProjection` is the projection `V ×[Y] X ⟶ V`, viewed as a morphism
in the small étale site of `Y`. The module sets up this map for comparisons
involving local Hom and extension by zero for sheaves of modules.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace OpenHomRestrictionComparison
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
variable [X.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]

/-- The actual cartesian projection, regarded as an etale morphism over Y. -/
def siteProjection (V : Y.Etale) :
    (etaleRestriction j).obj ((smallEtalePullback j).obj V) ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom j) (by exact pullback.condition)

variable (B : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R, (etaleRestriction j).op.HasLeftKanExtension F]
variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (K : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

variable {F K}

end OpenHomRestrictionComparison
