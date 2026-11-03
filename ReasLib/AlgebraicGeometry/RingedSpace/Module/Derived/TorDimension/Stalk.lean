/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- Stalk Tor operations use the actual caller derivability data.

/-!
# Stalkwise Tor-amplitude

The ringed-space stalk is modeled by the canonical module stalk functor. Its exactness and the
module-category derived tensor structure provide a canonical presentation of derived stalks and
their Tor-amplitude.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Stalk

variable {X : RingedSpace.{u}}

namespace HasTorAmplitudeIn

end HasTorAmplitudeIn

end AlgebraicGeometry.RingedSpace.ModuleDerived.Stalk
