/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace.Twist
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent

/-!
# Ingredients for Serre vanishing on algebraic spaces

This module reexports higher direct images of module sheaves on small étale sites,
coherent modules, and the twisting sheaf `𝒪(1)` on projective space over an algebraic
space. Tensor powers of `𝒪(1)` give the positive twists used in Serre vanishing,
which concerns the vanishing of higher direct images of coherent modules after
sufficiently large twists.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

end AlgebraicGeometry.AlgebraicSpace.Modules
