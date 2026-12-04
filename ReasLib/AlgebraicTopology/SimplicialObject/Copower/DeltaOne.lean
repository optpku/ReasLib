/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Endpoint
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Homotopy
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Contraction

/-!
# Copowers by the simplicial interval

This module gathers the constructions for the simplicial cylinder given by copowering a
simplicial object by the standard 1-simplex `Δ[1]`. It re-exports the degreewise endpoint
inclusions, the description of cylinder homotopies in terms of combinatorial simplicial
homotopies, and the theory of cylinder contractions induced by minimum and maximum on
`Δ[1]`.
-/
