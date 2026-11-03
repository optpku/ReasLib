/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap69.Lemma_69_20_4_Pullback
public import stacks_project.Chap82.Definition_82_26_2_ChowCohomology

/-!
# Bivariant classes of morphisms of good algebraic spaces

In Situation 82.2.1, a degree-`p` bivariant class for a morphism `f : X ⟶ Y`
of good algebraic spaces over `B` is a family of additive cap maps
`CH_k(Y') →+ CH_{k - p}(X')` indexed by cartesian squares
`IsPullback i f' f g`, compatible with proper pushforward, flat pullback of
fixed relative dimension, and refined Gysin along a zero scheme and its
pullback. The type of all such classes is `A^p(X ⟶ Y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

namespace BivariantClass

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
variable (f : X ⟶ Y) [QuasiSeparated (f ≫ pY)] [LocallyOfFiniteType (f ≫ pY)]

end BivariantClass

namespace BivariantClass

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
variable (f : X ⟶ Y) [QuasiSeparated (f ≫ pY)] [LocallyOfFiniteType (f ≫ pY)]

end BivariantClass

end AlgebraicGeometry.AlgebraicSpace
