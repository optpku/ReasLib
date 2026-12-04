/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.AdequateCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AdequateCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation.Underlying

/-!
# Affine comparison for adequate modules

This module collects the category-theoretic framework for affine comparison.
It re-exports full subcategories for adequate sheaves and adequate module-valued
functors, affine evaluation and its underlying module data, and the algebraic
framework for coreflection. It also exposes the general machinery for equivalences
and fully faithful adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules

namespace SheafOfModules.AffineAdeq

variable {τ : StandardTopology}

end SheafOfModules.AffineAdeq
