/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Finite
public import ReasLib.Algebra.Module.Graded.Left.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian finitely generated graded modules

Finitely generated graded modules form an abelian full subcategory over a Noetherian ring.
-/

@[expose] public section

noncomputable section

universe x w v u

open CategoryTheory

namespace GradedModule.Left

variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {κ : Type x} [DecidableEq κ] [AddAction ι κ]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

end GradedModule.Left
