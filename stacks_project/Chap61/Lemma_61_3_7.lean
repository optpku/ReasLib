/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

/- Lemma 61.3.7: if `p : Y ⟶ X` and `q : Z ⟶ X` are morphisms of locally ringed
spaces and the canonical adjunct `p⁻¹ 𝒪_X ⟶ 𝒪_Y` is an isomorphism, then forgetting
sheaf maps yields a bijection from morphisms `Over.mk q ⟶ Over.mk p` in the slice
`Over X` to morphisms over `forgetToTop.obj X`, sending `(f, f♯)` to the
underlying continuous map `f`. -/

end AlgebraicGeometry.LocallyRingedSpace
