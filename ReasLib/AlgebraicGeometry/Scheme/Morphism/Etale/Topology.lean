/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Étale morphisms and universal openness

This module re-exports étale morphisms and universal openness for
morphisms of schemes. Universal openness means that every base change
induces an open map on underlying spaces. Étale morphisms satisfy this
condition because they are flat and locally of finite presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

end AlgebraicGeometry.Etale
