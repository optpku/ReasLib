/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of complexes of modules on a ringed space

Taking stalks is functorial in a module sheaf.  This file exposes the induced functor and its
evaluation on homological complexes without fixing an indexing type or complex shape.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type v}

end AlgebraicGeometry.RingedSpace
