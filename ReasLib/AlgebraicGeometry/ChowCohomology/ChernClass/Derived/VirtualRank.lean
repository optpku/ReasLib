/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Binomial
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberEulerCharacteristic
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction.CapTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberEulerCharacteristic.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization

/-!
# Virtual rank imports for derived Chern classes

This module brings together the residue-field Euler characteristic of derived
fibers, its pullback setting, and the characterization of perfect complexes.
It also re-exports the Chern class interfaces for rank decompositions and
envelope descent, along with binomial operations and componentwise cap
transport.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

end AlgebraicGeometry.ChernClass.Derived

