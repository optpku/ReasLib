/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.LocalMorphismProperty
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.FiniteType
public import ReasLib.RingTheory.Topology.FiniteType.Reduction

/-!
# Finite type on reductions of formal algebraic spaces

Local finite type of the induced reduction morphism is characterized by finite
type on reduction on affine étale charts and covers.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite IsFormalAlgebraicSpace TopologicalRing RingHom

namespace AlgebraicGeometry.IsLocallyCountablyIndexed

end AlgebraicGeometry.IsLocallyCountablyIndexed
