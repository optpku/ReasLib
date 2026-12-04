/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AdicLimit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Canonical
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Background for derived adic limits

This module brings together adic limits of inverse systems of scheme modules,
derived sections, and quasi-coherent sheaves. It also re-exports homotopy
limits and the derived Milnor sequence for sequential inverse systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.AdicLimit

variable {X : Scheme.{u}} (I : X.IdealSheafData)
variable (F : SequentialInverseSystem X.Modules)

end AlgebraicGeometry.Scheme.Modules.AdicLimit

end
