/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Modules on the small affine Zariski and étale sites

This module defines the structure sheaves and the restriction and associated-module functors used
to compare quasi-coherent modules on a scheme with modules on its small affine sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- The commutative global-functions presheaf on the selected small affine site. -/
def commStructurePresheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (site τ S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (toOver τ S).op ⋙ (Over.forget S).op ⋙ Scheme.Γ

/-- The underlying ring-valued structure presheaf on the selected small affine site. -/
abbrev structurePresheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (site τ S)ᵒᵖ ⥤ RingCat.{u} :=
  ringPresheafOfComm (commStructurePresheaf τ S)

namespace restriction

end restriction

namespace qcRestriction

end qcRestriction

namespace associated

end associated

end AlgebraicGeometry.SmallStandardTopology.Affine
