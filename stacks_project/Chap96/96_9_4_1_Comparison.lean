/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Comparison

/-!
# Small-étale comparison morphisms of module sheaves on a CFG

A morphism `φ : x ⟶ y` in a category fibred in groupoids over `(Sch/S)_fppf`
induces a comparison morphism of `𝒪_{U_étale}`-modules
`c_φ : a_small^*(F|_{V_étale}) ⟶ F|_{U_étale}` from the cartesian fill-in of
the pullback square of `a = (X.p.map φ).left`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
