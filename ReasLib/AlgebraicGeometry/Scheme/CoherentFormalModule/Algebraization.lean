/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.IdealPower

/-!
# Algebraization of maps of coherent formal modules

This file records algebraization data and uniqueness for maps between coherent formal modules
and completions of coherent modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

variable {X : Scheme.{u}}

/-- A morphism of scheme modules has kernel and cokernel uniformly annihilated on affine opens
by powers of an ideal sheaf. -/
def HasIdealPowerTorsionKernelCokernel
    (I : X.IdealSheafData) {M N : X.Modules} (f : M ⟶ N) : Prop :=
  IsAnnihilatedByIdealPowerOnAffineOpens I (kernel f) ∧
    IsAnnihilatedByIdealPowerOnAffineOpens I (cokernel f)

/-- Kernel-and-cokernel ideal-power torsion is the conjunction of the corresponding
annihilation conditions. -/
theorem hasIdealPowerTorsionKernelCokernel_iff
    (I : X.IdealSheafData) {M N : X.Modules} (f : M ⟶ N) :
    HasIdealPowerTorsionKernelCokernel I f ↔
      IsAnnihilatedByIdealPowerOnAffineOpens I (kernel f) ∧
        IsAnnihilatedByIdealPowerOnAffineOpens I (cokernel f) :=
  Iff.rfl

end Modules

namespace CoherentCompletion

end CoherentCompletion

end AlgebraicGeometry.Scheme
