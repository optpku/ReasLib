/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Lifting
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/-
Lemma 37.81.1: for affine schemes, a morphism is a closed immersion exactly when it
has the right lifting property against `Spec.map φ : Spec B ⟶ Spec A` for every injective
commutative-ring morphism `φ : A ⟶ B`; this encodes the displayed square and its diagonal
lift making both triangles commute.
-/

