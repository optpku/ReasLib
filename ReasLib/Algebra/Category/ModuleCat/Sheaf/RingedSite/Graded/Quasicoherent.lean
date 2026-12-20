/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra

/-! # Quasi-coherent graded algebra sheaves

For a sheaf of commutative rings on a site and a grading by an additive monoid, a graded
algebra sheaf is quasi-coherent if its component in every degree is quasi-coherent as a
sheaf of modules over the base ring sheaf. This module defines the predicate
`GradedAlgebraSheaf.IsQuasicoherent` by requiring quasi-coherence in each degree.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

/-- A graded algebra sheaf is quasi-coherent when each of its degreewise module sheaves is
quasi-coherent. -/
abbrev IsQuasicoherent (𝒜 : GradedAlgebraSheaf 𝒪 ι) : Prop :=
  ∀ n : ι, (𝒜.obj n).IsQuasicoherent

end SheafOfModules.RingedSite.GradedAlgebraSheaf
