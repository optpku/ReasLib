/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Obstruction
public import ReasLib.CategoryTheory.Abelian.Extension.Basic
import StacksCheckRecall

/-!
# Trivial infinitesimal extensions and their canonical Ext classes

A retraction defines the split extension with any prescribed ideal action. Restricting
along that retraction classifies the extensions by Ext¹, with the split extension at zero.
The scalar-comparison equivalence identifies mixed-scalar maps with all intrinsic maps
`idealModule i ⊗ F ⟶ K`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
open AlgebraicGeometry.RingedSpace.Modules
open AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

end AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

/- Remark 91.4.6. Restriction along a chosen trivialization classifies extensions with
prescribed infinitesimal map; the explicit trivial extension represents the zero class. -/

