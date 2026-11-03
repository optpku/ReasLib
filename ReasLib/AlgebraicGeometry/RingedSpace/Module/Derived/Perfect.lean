/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Perfect derived modules on ringed spaces

Derived perfectness on a ringed space is the specialization of the ringed-site property to the
canonical site of opens.  Complex perfectness lives in `Module/Complex/Perfect.lean`, and
open-cover criteria are kept in the `Perfect.Local` leaf.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace ModuleDerived

namespace Perfect

end Perfect

end ModuleDerived

end AlgebraicGeometry.RingedSpace

namespace SheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u}}

end SheafOfModules
