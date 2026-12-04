/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent

/-!
# Perfect complexes, cohomology and support

This module re-exports the perfectness, cohomology sheaf and quasi-coherence
interfaces used in perfect approximation on schemes. It also exposes the
support condition for a derived module, which requires each cohomology sheaf
to be supported on the specified subset.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace HasPerfectApproximation

end HasPerfectApproximation

end AlgebraicGeometry.Scheme
