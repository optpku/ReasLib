/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Data.Quot
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare.Relation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification

/-!
# Pushout algebraic space of a separated étale open span

The quotient `W = (U ⊔ V) / R` of the five-summand étale equivalence
relation is an algebraic space over `S`, and supplies the
canonical maps of the pushout of an open immersion along a separated étale
morphism. The objectwise quotient is kept as a Type `u` presheaf; `W` is the
Type `u` quotient obtained on the certified small étale sites of test schemes.
The étale equivalence relation makes this quotient an fppf sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare

variable {S : Scheme.{u}}

/-- A `T`-point of the pointwise coproduct of `U` and `V`. -/
abbrev uvPoint (U V : AlgebraicSpace S) (T : Over S) : Type u :=
  U.functorOfPoints.obj (op T) ⊕ V.functorOfPoints.obj (op T)

/-- Restriction of a pointwise coproduct section along a morphism of schemes over `S`. -/
def uvPointMap {U V : AlgebraicSpace S} {T T' : Over S} (g : T' ⟶ T) :
    uvPoint U V T → uvPoint U V T' :=
  Sum.map (fun u ↦ U.functorOfPoints.map g.op u) (fun v ↦ V.functorOfPoints.map g.op v)

/-- Restriction of pointwise coproduct sections is functorial in the test scheme. -/
theorem uvPointMap_comp {U V : AlgebraicSpace S} {T T' T'' : Over S}
    (g : T' ⟶ T) (f : T'' ⟶ T') (x : uvPoint U V T) :
    uvPointMap f (uvPointMap g x) = uvPointMap (f ≫ g) x :=
  match x with
  | Sum.inl u =>
      congrArg Sum.inl <|
        (CategoryTheory.comp_apply (U.functorOfPoints.map g.op)
            (U.functorOfPoints.map f.op) u).symm.trans <|
          congrArg (fun φ ↦ φ u) (U.functorOfPoints.map_comp g.op f.op).symm
  | Sum.inr v =>
      congrArg Sum.inr <|
        (CategoryTheory.comp_apply (V.functorOfPoints.map g.op)
            (V.functorOfPoints.map f.op) v).symm.trans <|
          congrArg (fun φ ↦ φ v) (V.functorOfPoints.map_comp g.op f.op).symm

/-- Evaluate a compatible pair of maps `U ⟶ B` and `V ⟶ B` on a pointwise coproduct section. -/
def uvHomApp {U V B : AlgebraicSpace S} (hU : U ⟶ B) (hV : V ⟶ B) {T : Over S} :
    uvPoint U V T → B.functorOfPoints.obj (op T) :=
  Sum.elim (fun u ↦ hU.app (op T) u) (fun v ↦ hV.app (op T) v)

/-- The evaluation map `uvHomApp` is natural in the test scheme. -/
theorem uvHomApp_natural {U V B : AlgebraicSpace S} (hU : U ⟶ B) (hV : V ⟶ B)
    {T T' : Over S} (g : T' ⟶ T) (x : uvPoint U V T) :
    B.functorOfPoints.map g.op (uvHomApp hU hV x) = uvHomApp hU hV (uvPointMap g x) :=
  match x with
  | Sum.inl u => (NatTrans.naturality_apply hU g.op u).symm
  | Sum.inr v => (NatTrans.naturality_apply hV g.op v).symm

end AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare
