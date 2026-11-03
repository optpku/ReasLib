/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Effective
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

open Scheme.Hom

/- Lemma 62.8.5: Let `f : X ⟶ S` be a morphism of schemes. Assume `S` locally
Noetherian and `f` locally of finite type. Let `r, e ≥ 0` be integers. Let `α`
be a relative `r`-cycle on `X / S`. Let `{f_i : X_i ⟶ X}` be a jointly
surjective family of flat morphisms, locally of finite type, and of relative
dimension `e`. Then `α` is effective if and only if each flat pullback
`f_i^* α` is effective. -/

end AlgebraicGeometry
