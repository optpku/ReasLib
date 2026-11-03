/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Basic
public import ReasLib.AlgebraicGeometry.Crystalline.Frobenius.Lift
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.BaseSections
public import stacks_project.Chap60.Remark_60_24_9_Base_change_isomorphism_RingedGeometry
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients CrystallineRingedGeometry
open Scheme.IdealSheafData RingedSite.ToposHom ULift

universe u

noncomputable section

namespace CrystallineCoefficient

variable {p : ℕ} [Fact p.Prime] {A : DividedPowerRing.{u}}

end CrystallineCoefficient

open CrystallineCoefficient

variable {p : ℕ} [Fact p.Prime] {A : DividedPowerRing.{u}}

namespace CrystallineCoefficient

end CrystallineCoefficient

/- 60.26.4.3: the ordinary Frobenius coefficient morphism of a finite locally free
crystal induces the A-linear arrow on derived crystalline global sections. -/

