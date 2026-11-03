/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Monoid
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Multiplication
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded tensor powers on ringed spaces

This file is the geometric facade for the topology-independent graded tensor-power algebra.
`mon` is the canonical Mathlib monoid object in naturally graded module sheaves; `graded` retains
the sectionwise presentation used by the local-section and graded-module APIs.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorPower

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.TensorPower
