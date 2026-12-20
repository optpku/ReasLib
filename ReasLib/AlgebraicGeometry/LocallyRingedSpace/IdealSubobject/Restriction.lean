/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenRestriction
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction

/-!
# Restriction of kernel ideal sheaves
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom.KernelIdealRestriction

/-- The pullback of the kernel-ideal inclusion along an ambient open immersion, regarded as a
map to the structure sheaf of the restricted target. -/
@[stacks 01IN "restriction pullback of the kernel-ideal inclusion"]
noncomputable abbrev toStructureSheaf
    {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) (U : Opens X) :
    (RingedSpace.Hom.pullback (X.ofRestrict U.isOpenEmbedding).toShHom).obj
        (kernelIdealSheaf i) ⟶
      SheafOfModules.unit
        (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding).toRingedSpace) :=
  (kernelIdealSubobject i).pullbackMap (X.ofRestrict U.isOpenEmbedding)

end AlgebraicGeometry.LocallyRingedSpace.Hom.KernelIdealRestriction
