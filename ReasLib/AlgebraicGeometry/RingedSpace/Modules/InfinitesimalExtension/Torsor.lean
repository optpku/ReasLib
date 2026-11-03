/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import ReasLib.CategoryTheory.Abelian.Extension.Classification
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

/-!
# Torsor of infinitesimal extensions

Along a first-order thickening, isomorphism classes of extensions with a fixed
infinitesimal map form a principal homogeneous space under Baer sum with
`𝒪_X`-extension classes, canonically identified with `Ext¹` by
`ExtensionClass.toExt`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X X' : RingedSpace.{u}}
variable {i : X ⟶ X'} [IsFirstOrderThickening i]
variable {F K : X.Modules}

namespace IsoClass

end IsoClass

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
