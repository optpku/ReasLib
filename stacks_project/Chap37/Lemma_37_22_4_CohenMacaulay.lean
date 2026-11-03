/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/- The pointwise Cohen--Macaulay predicate for scheme morphisms. -/
#check (AlgebraicGeometry.Scheme.Hom.CohenMacaulayAt :
  {X Y : Scheme.{u}} → (X ⟶ Y) → X → Prop)

/- The defining criterion for pointwise Cohen--Macaulayness. -/

/- Pointwise Cohen--Macaulayness implies pointwise flatness. -/

/- Pointwise Cohen--Macaulayness implies Cohen--Macaulayness of the
distinguished fibre stalk. -/

/- The global Cohen--Macaulay predicate for scheme morphisms. -/
#check (AlgebraicGeometry.CohenMacaulay :
  {X Y : Scheme.{u}} → (X ⟶ Y) → Prop)

/- A globally Cohen--Macaulay scheme morphism is flat. -/

/- A locally Noetherian fibre of a globally Cohen--Macaulay morphism is a
Cohen--Macaulay scheme. -/

/- The pointwise characterization of global Cohen--Macaulayness. -/

/- The flat-and-fibres characterization of global Cohen--Macaulayness. -/

end AlgebraicGeometry
