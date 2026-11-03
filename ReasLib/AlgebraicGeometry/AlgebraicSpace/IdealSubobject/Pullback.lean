/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject

/-!
# Inverse-image ideals on algebraic spaces

The inverse-image ideal of `I ⊂ 𝒪_X` along `f : Y ⟶ X` is the image of the
canonical map `f^* I ⟶ 𝒪_Y` obtained from `f^* I ⟶ f^* 𝒪_X` and the unit
comparison `f^* 𝒪_X ⟶ 𝒪_Y`.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IdealSubobject

end IdealSubobject

end AlgebraicGeometry.AlgebraicSpace
