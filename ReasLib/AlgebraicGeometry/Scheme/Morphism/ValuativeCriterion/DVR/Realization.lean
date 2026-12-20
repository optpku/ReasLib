/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Topology.DiscreteValuation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# DVR-valuative squares from specialization realizations

This leaf is the one-way bridge from the topology realization owner to the
Morphism-valuative-criterion owners.  The topology leaves do not depend on
this file; callers that already have a `DvrRealization` can use the canonical
criterion payload without rebuilding a square by hand.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace _root_.Specializes.DvrRealization

/-- Turn a discrete valuation realization into the corresponding Mathlib DVR-valuative square. -/
@[stacks 054F "DVR realization as a DVR-valuative square"]
noncomputable def toDvrValuativeCommSq
    {X Y : Scheme.{u}} {x' x : X} (D : DvrRealization x' x) (f : X ⟶ Y) :
    AlgebraicGeometry.DvrValuativeCommSq f :=
  ⟨D.toValuativeCommSq f, D.dvr⟩

namespace WithFieldMap

end WithFieldMap

end _root_.Specializes.DvrRealization
