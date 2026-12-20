/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degeneration of Grothendieck spectral sequences

This file transports single-row and single-column degeneration from a neutral filtered
realization to the canonical page-two and abutment objects of a Grothendieck spectral sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [HasInjectiveResolutions B]
variable (G : B ⥤ C) [G.Additive]
variable (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
variable (RGF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C)
variable (X : DerivedCategory.Plus A)

namespace PageTwo

/-- The canonical Grothendieck second-page targets are concentrated in row `q`. -/
@[stacks 015N "Grothendieck second page concentrated in one row"]
def IsConcentratedInRow (q : ℤ) : Prop :=
  ∀ p : ℕ, ∀ q' : ℤ, q' ≠ q → IsZero (pageTwo G RF X p q')

/-- The canonical Grothendieck second-page targets are concentrated in column `p`. -/
@[stacks 015N "Grothendieck second page concentrated in one column"]
def IsConcentratedInColumn (p : ℕ) : Prop :=
  ∀ p' : ℕ, ∀ q : ℤ, p' ≠ p → IsZero (pageTwo G RF X p' q)

end PageTwo

end CategoryTheory.Functor.RightDerived.Grothendieck
