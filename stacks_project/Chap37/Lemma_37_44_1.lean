/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Criteria
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.44.1: for a morphism of schemes, finiteness is equivalent to properness
with finite point-set fibres, to properness and local quasi-finiteness, and to being
universally closed, separated, locally of finite type, with finite point-set fibres. -/

