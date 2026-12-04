/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.GDelta.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.AxiomA8
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.Pushforward

/-!
# Blowups in the pre-Weil cohomology setting

This module brings together the geometry of blowups in ideal sheaves and
pre-Weil cohomological operations. The imported pushforward pairs a source
class with pullbacks of target classes using the source trace, then contracts
the resulting functional against the diagonal tensor of the target.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

universe u v w

namespace WeilCohomology.PreWeilTheory

end WeilCohomology.PreWeilTheory
