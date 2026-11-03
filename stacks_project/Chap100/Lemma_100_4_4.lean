/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Surjective
import StacksCheckRecall

/-!
# Points-map characterization of surjective representable morphisms

A morphism of algebraic stacks representable by algebraic spaces is surjective
in the sense of Section 100.3 if and only if the induced map of points is
surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

/- Lemma 100.4.4: Let `f : X ⟶ Y` be a morphism of algebraic stacks which is
representable by algebraic spaces. Then `Points.map f : Points X → Points Y` is
surjective if and only if `f` is surjective in the sense of Section 100.3. -/

/- If a morphism of algebraic stacks representable by algebraic spaces induces a
surjective map of points, then it is surjective in the sense of Section 100.3. -/

/- A 1-morphism of algebraic stacks which is surjective in the sense of
Section 100.3 induces a surjective map of points. -/

/- A morphism of algebraic stacks representable by algebraic spaces has the
algebraic-space surjectivity property on scheme-slice representing morphisms if
and only if the induced map of points is surjective. -/

