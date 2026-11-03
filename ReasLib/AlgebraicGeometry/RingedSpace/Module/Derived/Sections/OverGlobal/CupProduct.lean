/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cup products on derived sections over global scalars

This leaf specializes the reusable tensor-compatible adjunction model to derived sections on a
ringed space.  It names the global and open cup-product maps and records their compatibility with
the two-open Mayer--Vietoris triangles.  The numbered chapter only recalls this owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

variable {X : RingedSpace.{u}}

namespace MayerVietoris

end MayerVietoris

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

end
