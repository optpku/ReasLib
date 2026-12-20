/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Representation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.AffineComparison
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Yoneda comparison for the constructed finite étale representation

The forward comparison evaluates functions on affine test opens and glues the resulting
scheme morphisms over the pulled base-open cover. The reverse map restricts the actual
universal section, glued from the affine universal sections. Sheafification transports
these same two implemented directions to the source-facing sheaf comparison.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteLocallyConstant

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [Sheaf.IsFiniteLocallyConstant F]

/-- An affine open in a test object is an actual étale object over the original scheme. -/
abbrev testAffineEtale (V : X.Etale) (W : V.left.affineOpens) : X.Etale :=
  Scheme.Etale.mk ((W : V.left.Opens).ι ≫ V.hom)

instance testAffineEtale_isAffine (V : X.Etale) (W : V.left.affineOpens) :
    IsAffine (testAffineEtale V W).left := W.property

/-- The inclusion of a test affine open into its original étale object. -/
def testAffineEtaleMap (V : X.Etale) (W : V.left.affineOpens) : testAffineEtale V W ⟶ V :=
  MorphismProperty.Over.homMk (W : V.left.Opens).ι rfl

/-- Pulling a base affine open to a test scheme gives an actual object of its affine-base slice. -/
def baseOpenTest (V : X.Etale) (U : X.affineOpens) : Over (affineOpenEtale U) := by
  letI : Etale (pullback.snd V.hom (U : X.Opens).ι) :=
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback V.hom (U : X.Opens).ι) V.prop
  exact Over.mk (MorphismProperty.Over.homMk (pullback.snd V.hom (U : X.Opens).ι) rfl :
    Scheme.Etale.mk (pullback.snd V.hom (U : X.Opens).ι ≫ (U : X.Opens).ι) ⟶ affineOpenEtale U)

/-- The base-open pullback chart maps to the original test object. -/
def baseOpenTestMap (V : X.Etale) (U : X.affineOpens) : (baseOpenTest V U).left ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom (U : X.Opens).ι) pullback.condition

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
