/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.CostructuredArrowTopology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.AbelianPushforward
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive

/-!
# Primed comma sites and the higher-direct-image cohomology presheaf

For `f : X ⟶ Y` smooth (resp. flat) and `y` in the lisse-étale (resp. flat-fppf)
site of `Y`, the primed fibre product `(V ×_{y, Y} X)'` is the costructured
arrow category of the restricted site functor at `y`. The cohomology presheaf
sends `y` to global cohomology of `(pr')⁻¹ H` on that primed site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Abelian CategoryTheory.Limits
open Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
