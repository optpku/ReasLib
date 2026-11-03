/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.LocalMorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.FiniteType
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.RingTheory.Topology.FiniteType

/-!
# Local finite type on the chosen fppf site

Local finite type of morphisms of locally countably indexed formal algebraic
spaces is characterized by taut, topologically finite-type affine étale charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsLocallyCountablyIndexed

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.IsLocallyCountablyIndexed
