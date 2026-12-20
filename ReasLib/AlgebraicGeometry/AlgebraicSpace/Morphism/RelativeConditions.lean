/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PropertyBeta
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Relative conditions on morphisms of algebraic spaces

A morphism has property (β), is decent, or is reasonable when every pullback along
a morphism from a scheme has the corresponding property as an algebraic space.
Each condition is preserved under arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces has property (β) if every scheme-valued pullback of its
source has property (β). -/
@[mk_iff]
class PropertyBeta {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square against a scheme over `S` has property (β). -/
  ofOver_isPullback {T : Over S} {P : AlgebraicSpace S} {g : ofOver T ⟶ Y}
      {pT : P ⟶ ofOver T} {pX : P ⟶ X} :
    IsPullback pT pX g f → HasPropertyBeta P

namespace PropertyBeta

end PropertyBeta

/-- A morphism of algebraic spaces is decent if every scheme-valued pullback of its source is
a decent algebraic space. -/
@[mk_iff]
class Decent {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square against a scheme over `S` is decent. -/
  ofOver_isPullback {T : Over S} {P : AlgebraicSpace S} {g : ofOver T ⟶ Y}
      {pT : P ⟶ ofOver T} {pX : P ⟶ X} : IsPullback pT pX g f → IsDecent P

namespace Decent

end Decent

/-- A morphism of algebraic spaces is reasonable if every scheme-valued pullback of its source
is a reasonable algebraic space. -/
@[mk_iff]
class Reasonable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square against a scheme over `S` is reasonable. -/
  ofOver_isPullback {T : Over S} {P : AlgebraicSpace S} {g : ofOver T ⟶ Y}
      {pT : P ⟶ ofOver T} {pX : P ⟶ X} : IsPullback pT pX g f → IsReasonable P

namespace Reasonable

end Reasonable

end AlgebraicGeometry.AlgebraicSpace
