/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.3.2 (1): let `S` be a scheme. Let `X` be an algebraic space over `S`. Among the
absolute separation axioms of Definition 66.3.1, absolute separatedness of `X` implies
absolute local separatedness and absolute quasi-separatedness, and hence (with (2)) all of
the others. -/

/- Lemma 66.3.2 (2): let `S` be a scheme. Let `X` be an algebraic space over `S`. Absolute
quasi-separatedness of `X` implies that `X` is absolutely Zariski locally quasi-separated. -/

