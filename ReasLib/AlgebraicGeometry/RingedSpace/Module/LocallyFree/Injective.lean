/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract.Injective
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite locally free tensor factors and injectives on ringed spaces

Finite locally free module sheaves are locally finite-free retracts, so the site-level duality
API makes their tensor functors preserve injective objects automatically.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : RingedSpace.{u}}

section Inference

variable (E : X.Modules) [E.IsFiniteLocallyFree]

end Inference

end SheafOfModules.IsFiniteLocallyFree
