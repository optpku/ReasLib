/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk

/-!
# Derived fibers and Betti numbers

This module re-exports minimal free models over local rings, where the
cohomology of the derived tensor product with the residue field records the
ranks of the free terms. It also exposes pseudo-coherence, derived pullback,
and stalkwise Tor amplitude, together with constructibility and
semicontinuity for studying how these ranks vary across a scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
