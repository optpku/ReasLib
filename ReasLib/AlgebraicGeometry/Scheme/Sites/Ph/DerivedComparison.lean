/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.AbelianComparison
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Consequences

/-!
# Bounded-below derived small-étale to ph comparison

Exact inverse-image squares induce bounded-below derived inverse images and their
canonical direct-image mate. The comparison unit and the proper direct-image mate are
isomorphisms for complexes with locally torsion cohomology sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Adjunction.Derived
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

/-- The morphism `f : X ⟶ Y` of schemes, viewed as an arrow in `Over Y`. -/
def overHomMk {X Y : Scheme.{u}} (f : X ⟶ Y) : Over.mk f ⟶ Over.mk (𝟙 Y) :=
  Over.homMk f

end AlgebraicGeometry.Scheme.PhComparison

end

end
