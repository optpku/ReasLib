/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.BaseChange
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# The scheme glued from finite locally constant affine algebras

The actual affine spectra and restriction maps form native relative gluing data over the
directed affine-open cover. Their cartesian squares come from the explicit algebra
base-change inverse. The resulting scheme and structure morphism are concrete gluing data.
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

/-- A base affine open regarded as its actual object of the small étale site. -/
abbrev affineOpenEtale (U : X.affineOpens) : X.Etale :=
  Scheme.Etale.mk (U : X.Opens).ι

instance affineOpenEtale_isAffine (U : X.affineOpens) : IsAffine (affineOpenEtale U).left :=
  U.property

/-- Inclusion of base affine opens is the corresponding actual map of étale objects. -/
def affineOpenEtaleMap {U V : X.affineOpens} (h : U ≤ V) : affineOpenEtale U ⟶ affineOpenEtale V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
