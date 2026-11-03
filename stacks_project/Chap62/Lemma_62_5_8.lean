/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.BaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 62.5.8 (1): if `f : X ⟶ S` is locally of finite type, `g : S' ⟶ S` is
surjective, and `f' : X' ⟶ S'` is a base change of `f`, then a point of `X` of
residue-field transcendence degree `r` lifts to a point of `X'` of the same
transcendence degree. -/

/- Lemma 62.5.8 (2): in the setting of (1), if `S''` is a fibre product of `g`
with itself and `f'' : X'' ⟶ S''` is a further base change of `f`, then any two
lifts of a residue-field transcendence degree `r` point of `X` to `X'` are the
images of a point of `X''` of the same transcendence degree. -/

