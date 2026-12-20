/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.Topology.KrullDimension.Local

/-!
# Étale Krull dimension of algebraic spaces

The étale Krull dimension is the supremum of local dimensions of étale scheme charts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The étale Krull dimension of an algebraic space is the supremum of the local
topological Krull dimensions at points of all its étale scheme charts. -/
noncomputable def etaleKrullDim {S : Scheme.{u}} (X : AlgebraicSpace S) : WithBot ℕ∞ :=
  ⨆ (T : Over S) (f : ofOver T ⟶ X)
    (_ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf f) (t : T.left),
    topologicalKrullDimAt t

end AlgebraicGeometry.AlgebraicSpace
