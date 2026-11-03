/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FppfDescent
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 74.8.1 (1): if `f ≫ g` is a flat morphism of algebraic spaces over `S`
and `f` is a surjection of sheaves on `(Sch/S)_fppf`, then `g` is flat. -/

/- Lemma 74.8.1 (2): if `f ≫ g` is locally of finite type as a morphism of
algebraic spaces over `S` and `f` is a surjection of sheaves on `(Sch/S)_fppf`,
then `g` is locally of finite type. -/

/- Lemma 74.8.1 (3): if `f ≫ g` is locally of finite presentation as a morphism
of algebraic spaces over `S` and `f` is a surjection of sheaves on
`(Sch/S)_fppf`, then `g` is locally of finite presentation. -/

