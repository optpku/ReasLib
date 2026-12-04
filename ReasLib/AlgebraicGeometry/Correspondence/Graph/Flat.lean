/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Imports for flat pullback of graph correspondences

This module re-exports the graph and Chow correspondence imports together
with flat pullback for bivariant classes and the theory of open immersions.
These imports provide the setting for restricting graph correspondences
along open immersions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence
