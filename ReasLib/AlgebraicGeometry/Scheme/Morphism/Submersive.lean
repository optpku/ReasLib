/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Basic

/-!
# Submersive morphisms of schemes

This module defines submersive scheme morphisms through quotient maps on
underlying topological spaces. The universal condition is expressed through
`MorphismProperty.universally`, together with its composition and base-change
operations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The scheme-morphism property of being a quotient map on underlying topological spaces. -/
abbrev submersiveProperty : MorphismProperty Scheme.{u} :=
  topologically @Topology.IsQuotientMap

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A scheme morphism is submersive when its map of underlying topological spaces is a
quotient map. -/
class Submersive (f : X ⟶ Y) : Prop where
  isQuotientMap : submersiveProperty f

/-- A scheme morphism is universally submersive when every base change is submersive. -/
class UniversallySubmersive (f : X ⟶ Y) : Prop where
  universally : submersiveProperty.universally f

end

section

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

end

end AlgebraicGeometry
