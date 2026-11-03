/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Characterizations of perfect derived modules on ringed spaces

The public statements use the native ringed-space predicates and the tensor product over the
structure sheaf. Derivability of this fixed tensor is supplied for the spaces whose Tor
predicates appear in each statement.
-/

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

section LocalTorCharacterization

end LocalTorCharacterization

end AlgebraicGeometry.RingedSpace.ModuleDerived
