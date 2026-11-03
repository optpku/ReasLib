/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Evaluation pairings on global sections

This leaf owns the global-sections form of the evaluation pairing between a
module sheaf and its internal-Hom dual. It is independent of a particular
trivialization or base-change argument; those hypotheses prove bijectivity in
downstream applications.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/- Global-sections constructions involving internal-Hom duals of module sheaves. -/
namespace GlobalSections

end GlobalSections

end AlgebraicGeometry.RingedSpace
