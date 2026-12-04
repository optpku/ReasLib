/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedTopos
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Injective complexes and modules on étale ringed topoi

This module reexports the small-to-big étale morphism of ringed topoi,
module categories on ringed topoi, and the equivalence of module categories
induced by an isomorphism of coefficient sheaves. It also exports the abelian
category of sheaves of modules, preservation of injectives, the action of
additive functors on complexes, and K-injective complexes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig.Module

end AlgebraicGeometry.Scheme.Etale.SmallToBig.Module

end
