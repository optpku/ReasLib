/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap39.Lemma_39_13_4_Groupoid
public import stacks_project.Chap39.«39_13_5_1_Pullback»

/-!
# Comparison of the two groupoid-scheme interfaces

This module regards a `Scheme.Groupoid` as the older `GroupoidScheme` interface and reuses the
canonical pullback comparison there.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Groupoid

/-- Regard a diagrammatic groupoid scheme as a pointwise `GroupoidScheme`. -/
def toGroupoidScheme {S : Scheme.{u}} (G : Groupoid S) :
    AlgebraicGeometry.GroupoidScheme S where
  U := G.U
  R := G.R
  s := G.s
  t := G.t
  c := G.c
  e := G.e
  i := G.i
  comp_source := G.comp_source
  comp_target := G.comp_target
  identity_source := G.identity_source
  identity_target := G.identity_target
  inverse_source := G.inverse_source
  inverse_target := G.inverse_target
  associativity := G.associativity
  right_identity := G.right_identity
  left_identity := G.left_identity
  inverse_comp := G.inverse_comp
  comp_inverse := G.comp_inverse

/-- The comparison preserves the object scheme. -/
theorem toGroupoidScheme_U {S : Scheme.{u}} (G : Groupoid S) :
    G.toGroupoidScheme.U = G.U := rfl

/-- The comparison preserves the arrow scheme. -/
theorem toGroupoidScheme_R {S : Scheme.{u}} (G : Groupoid S) :
    G.toGroupoidScheme.R = G.R := rfl

/-- The comparison preserves the source map. -/
theorem toGroupoidScheme_s {S : Scheme.{u}} (G : Groupoid S) :
    G.toGroupoidScheme.s = G.s := rfl

/-- The comparison preserves the target map. -/
theorem toGroupoidScheme_t {S : Scheme.{u}} (G : Groupoid S) :
    G.toGroupoidScheme.t = G.t := rfl

end AlgebraicGeometry.Scheme.Groupoid
