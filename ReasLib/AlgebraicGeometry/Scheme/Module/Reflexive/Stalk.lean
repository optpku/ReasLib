/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Defs
public import ReasLib.AlgebraicGeometry.Noetherian.ClosedPoints
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reflexivity of stalks

This file relates reflexivity of a coherent module sheaf to reflexivity of its stalks.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]

end AlgebraicGeometry.Scheme.Modules
