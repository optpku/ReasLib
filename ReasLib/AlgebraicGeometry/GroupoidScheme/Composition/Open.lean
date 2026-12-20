/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.FieldTheory.IsAlgClosed.Cardinality
public import ReasLib.FieldTheory.Normal.Embeddings
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Field
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.RationalPoint
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Translation

/-!
# Composition with an open family of arrows

This module studies the image of the composition of an arbitrary family of arrows with an
open subscheme of the arrow scheme of a groupoid scheme over a field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The pullback over the object scheme parametrizing arrows in the family `z` that are
composable with arrows in the open subscheme `W`. -/
def compOpenDomain {S : Scheme.{u}} (G : GroupoidScheme S) {Z : Scheme.{u}}
    (z : Z ⟶ G.R.left) (W : Scheme.Opens G.R.left) : Over S :=
  let ZOver : Over S := Over.mk (z ≫ G.R.hom)
  let zOver : ZOver ⟶ G.R := Over.homMk z
  let WOver : Over S := Over.mk (W.ι ≫ G.R.hom)
  let wOver : WOver ⟶ G.R := Over.homMk W.ι
  let hs := zOver ≫ G.s
  let ht := wOver ≫ G.t
  Limits.pullback hs ht

/-- The morphism that composes the family of arrows `z` with the open subscheme `W`. -/
def compOpen {S : Scheme.{u}} (G : GroupoidScheme S) {Z : Scheme.{u}}
    (z : Z ⟶ G.R.left) (W : Scheme.Opens G.R.left) : G.compOpenDomain z W ⟶ G.R :=
  let ZOver : Over S := Over.mk (z ≫ G.R.hom)
  let zOver : ZOver ⟶ G.R := Over.homMk z
  let WOver : Over S := Over.mk (W.ι ≫ G.R.hom)
  let wOver : WOver ⟶ G.R := Over.homMk W.ι
  let hs := zOver ≫ G.s
  let ht := wOver ≫ G.t
  G.compose
    (Limits.pullback.fst hs ht ≫ zOver)
    (Limits.pullback.snd hs ht ≫ wOver)
    ((Category.assoc _ _ _).trans
      ((Limits.pullback.condition).trans (Category.assoc _ _ _).symm))

end AlgebraicGeometry.GroupoidScheme
