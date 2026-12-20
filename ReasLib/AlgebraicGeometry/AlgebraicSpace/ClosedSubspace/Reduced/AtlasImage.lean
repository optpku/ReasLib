/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-! # Reduced atlas and sheaf image of a closed subset

The vanishing ideal of the inverse image of a closed subset on an étale atlas defines a
reduced closed subscheme. Its relative sheaf image is a subfunctor of the ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open TopologicalSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ReducedClosed.AtlasImage

variable {S : Scheme.{u}} (X : AlgebraicSpace S) 

/-- The scheme of the ambient algebraic space's étale atlas, over the base. -/
abbrev atlasScheme := AtlasInput.scheme X
/-- The morphism from the ambient étale atlas to the algebraic space. -/
abbrev atlasMap := AtlasInput.map X

/-- The fppf sheaf represented by the ambient algebraic space. -/
def ambientSheaf : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨X.functorOfPoints, X.isSheaf⟩

end AlgebraicGeometry.AlgebraicSpace.ReducedClosed.AtlasImage

