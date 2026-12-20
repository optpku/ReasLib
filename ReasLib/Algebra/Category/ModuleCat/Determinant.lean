/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants in `ModuleCat`

This file bundles the algebraic determinant submodule as an object of `ModuleCat`.  It is a thin
categorical facade: all concrete data and universal properties remain owned by
`Module.Determinant`.
@stack 0FJA
@stack 0FJB
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Module.Determinant

universe u v

namespace ModuleCat.Determinant

variable (R : Type u) [CommRing R]

/-- The determinant submodule of a `ModuleCat R` object, bundled again in `ModuleCat R`.  The
output universe also contains the base ring because the ambient exterior algebra does. -/
@[stacks 0FJA "determinant object in ModuleCat"]
abbrev obj (M : ModuleCat.{v} R) : ModuleCat.{max u v} R :=
  ModuleCat.of R det[R](M)

/-- The exterior algebra of a `ModuleCat R` object, bundled as an ambient module object. -/
@[stacks 0FJA "ambient exterior algebra object in ModuleCat"]
abbrev ambient (M : ModuleCat.{v} R) : ModuleCat.{max u v} R :=
  ModuleCat.of R (ExteriorAlgebra R M)

/-- The determinant inclusion as a morphism in `ModuleCat R`. -/
@[stacks 0FJA "determinant inclusion in ModuleCat"]
abbrev ι (M : ModuleCat.{v} R) : obj R M ⟶ ambient R M :=
  ModuleCat.ofHom (Module.Determinant.ι R M)

end ModuleCat.Determinant
