/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints

/-!
# Birational Morphisms at Generic Points

This module defines birational scheme morphisms through their action on the
generic points of irreducible components and on the corresponding local rings.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

noncomputable section

/-- A scheme morphism is birational when it bijects the generic points of
irreducible components and induces an isomorphism on the stalk at every generic
point of the source. -/
class IsBirational {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- The underlying map bijects the generic points of irreducible components. -/
  bijOn_genericPoints : Set.BijOn f.base (genericPoints X) (genericPoints Y)
  /-- The stalk map at every source generic point is an isomorphism. -/
  isIso_stalkMap {η : X} : η ∈ genericPoints X → IsIso (f.stalkMap η)

namespace IsBirational

/-- The map on bundled generic points induced by a birational morphism. -/
def mapGenericPoint {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : IsBirational f)
    (η : genericPoints X) : genericPoints Y :=
  ⟨f η.1, hf.bijOn_genericPoints.mapsTo η.2⟩

/-- The stalk map of a birational morphism at a bundled generic point is an
isomorphism. -/
instance instIsIsoStalkMapAtGenericPoint {X Y : Scheme.{u}} {f : X ⟶ Y}
    [hf : IsBirational f] (η : genericPoints X) : IsIso (f.stalkMap η.1) :=
  hf.isIso_stalkMap η.2

end IsBirational

end

end AlgebraicGeometry
