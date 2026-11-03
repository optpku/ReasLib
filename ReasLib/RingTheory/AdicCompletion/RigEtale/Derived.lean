/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Rig-étaleness and the derived completed naive cotangent complex

Rig-étaleness over a Noetherian pair is characterized by annihilation of
the completed naive cotangent object in the derived category.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Algebra.RigEtale

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end Algebra.RigEtale
