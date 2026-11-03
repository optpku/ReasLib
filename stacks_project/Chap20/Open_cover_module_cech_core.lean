/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Lattice
public import stacks_project.Chap20.Open_cover_module_cech_explicit

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TopologicalSpace
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u}

local notation "ModX" => RingedSpace.Modules X

section

variable [HasProducts ModX]

noncomputable abbrev openCoverModuleCechTermFamily
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) :
    ℕ → ModX :=
  fun p ↦ openCoverModuleCechTerm 𝒰 ℱ p

noncomputable abbrev openCoverModuleCechDifferentialFamily
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) :
    (p : ℕ) → openCoverModuleCechTermFamily 𝒰 ℱ p ⟶
      openCoverModuleCechTermFamily 𝒰 ℱ (p + 1) :=
  fun p ↦ openCoverModuleCechDifferential 𝒰 ℱ p

end

section

variable [hP : HasProducts ModX]

end

section

variable [HasProducts ModX]
variable [HasZeroObject ModX]

end

section

variable [HasProducts ModX]

end

end AlgebraicGeometry.RingedSpace
