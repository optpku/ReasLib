/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Properties
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Compact-support direct image and torsion étale sheaves

This module re-exports compact-support direct image of abelian étale
sheaves along locally quasi-finite morphisms. It also re-exports the
torsion condition for abelian sheaves, which says that every section
has finite additive order after restriction to a covering family.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
  [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale

end
