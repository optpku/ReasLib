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

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Basic
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded.FromZero
public import ReasLib.CategoryTheory.Shift.ShiftedHom.AddCommGrp
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Filtered Extension Spectral Sequences

This file states the reusable target- and source-filtered forms of extension spectral
sequences.  Specializations to canonical filtrations live in the sibling `Target` and `Source`
modules.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Target

/-- Eventual vanishing of `Ext⁽n⁾(M, F^p K)` as the target filtration index tends to
`+∞`. -/
@[stacks 0G1X "target-filtration vanishing"]
def VanishesAbove (M : DerivedCategory A) (K : FilteredComplex A) : Prop :=
  ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
    IsZero (addCommGrp M (DerivedCategory.Q.obj (Stage.complex K p)) n)

end Target

namespace Source

/-- Eventual vanishing of `Ext⁽n⁾(M / F^p M, K)` as the source filtration index tends to
`-∞`. -/
@[stacks 0G1Z "source-filtration vanishing"]
def VanishesBelow (M : FilteredComplex A) (K : DerivedCategory A) : Prop :=
  ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p ≤ p₀ →
    IsZero (addCommGrp (DerivedCategory.Q.obj (M.quotient p)) K n)

end Source

end Derived

end CategoryTheory.DerivedCategory.Ext
