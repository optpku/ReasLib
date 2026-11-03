/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 74.8.5 (1): in a commutative triangle `f ≫ q = p` of algebraic spaces
over `S`, if `f` is surjective, flat, and locally of finite presentation and `p`
is syntomic, then `q` is syntomic. -/

/- Lemma 74.8.5 (2): in a commutative triangle `f ≫ q = p` of algebraic spaces
over `S`, if `f` is surjective, flat, and locally of finite presentation and `p`
is syntomic, then `f` is syntomic. Here `Syntomic p` and `f ≫ q = p` identify
with `Syntomic (f ≫ q)`. -/

