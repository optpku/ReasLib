/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# Étale-local lifting for smooth morphisms of algebraic spaces

A smooth morphism of algebraic spaces has the right lifting property against
an arbitrary thickening after passage to an étale covering of the thickened
object.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Smooth

/-- The dotted arrow `U' ⟶ X` exists after base change of a solid square along
`π : U' ⟶ T'`, i.e. both triangles of the pulled-back diagram commute. -/
def LiftsAlong {S : Scheme.{u}} {X Y T T' U' : AlgebraicSpace S}
    (f : X ⟶ Y) (i : T ⟶ T') (a : T ⟶ X) (b : T' ⟶ Y) (π : U' ⟶ T') : Prop :=
  ∃ l : U' ⟶ X,
    pullback.snd i π ≫ l = pullback.fst i π ≫ a ∧ l ≫ f = π ≫ b

end AlgebraicGeometry.AlgebraicSpace.Smooth
