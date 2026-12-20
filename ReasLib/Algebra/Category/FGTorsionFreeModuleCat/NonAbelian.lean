/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.FGTorsionFreeModuleCat.Kernels
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.CategoryTheory.Abelian.Images

/-!
# Multiplication by two on the torsion-free integer module

This module defines `FGTorsionFreeModuleCat.mulTwo`, the endomorphism of `ℤ` given by
multiplication by two. It illustrates why the category of finitely generated torsion-free
`ℤ`-modules fails to be abelian. The map is monic by injectivity and epic because
multiplication by two is injective in every torsion-free target. It has no inverse, since
`1` is outside its image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace FGTorsionFreeModuleCat

/-- Multiplication by two on the finitely generated torsion-free integer module. -/
def mulTwo : of ℤ ℤ ⟶ of ℤ ℤ :=
  ofHom (LinearMap.mulLeft ℤ (2 : ℤ))

end FGTorsionFreeModuleCat
