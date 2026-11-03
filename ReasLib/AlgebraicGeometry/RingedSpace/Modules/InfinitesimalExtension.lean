/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening

/-!
# Infinitesimal extensions of modules on first-order thickenings

An infinitesimal extension of an `𝒪_X`-module `ℱ` by `𝒦` along a first-order thickening
`i : X ⟶ X'` is a short exact sequence `0 ⟶ i_* 𝒦 ⟶ ℱ' ⟶ i_* ℱ ⟶ 0` of
`𝒪_{X'}`-modules whose infinitesimal map equals a prescribed `c : ℐ ⊗ ℱ ⟶ 𝒦`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite.IdealSheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X X' : RingedSpace.{u}}
variable (i : X ⟶ X') [IsFirstOrderThickening i]

namespace InfinitesimalExtension

variable {i}
variable {F K : X.Modules} 

namespace Hom

end Hom

end InfinitesimalExtension

end AlgebraicGeometry.RingedSpace.Modules
