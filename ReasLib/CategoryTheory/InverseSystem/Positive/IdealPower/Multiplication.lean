/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Presentation
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication diagrams on ideal-power quotient towers

For a representative `a ∈ I ^ d`, scalar multiplication on `F (d + n + 1)` descends along the
quotient transition to a map `F (n + 1) ⟶ F (d + n + 1)`.  The defining transition equation makes
this raising-degree map unique; its restriction supplies maps between the ideal-power terms.
`Presentation.multiplication` constructs these maps using kernels and normal epi and mono
universal properties, available in particular for modules and sheaves of modules.  The resulting
successor-row map is exposed for cohomological naturality arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.PNatInverseSystem.IdealPower

variable {A : Type w} [CommRing A]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear A C]

/-- Multiplication maps on a presented ideal-power quotient tower.

For `a ∈ I ^ d`, `stageMap` is the map induced on the quotient by scalar multiplication with
`a`; `termMap` is its restriction to the ideal-power terms. -/
@[stacks 0GYM "multiplication diagrams for an ideal-power quotient tower"]
structure Multiplication
    {I : Ideal A} {F : PNatInverseSystem C} (P : Presentation I F) where
  /-- Multiplication by a representative `a ∈ I ^ d` between ambient tower stages. -/
  stageMap : ∀ d n : ℕ, Ideal.AssociatedGraded.stage I A d →
    (F.stage (Nat.succPNat n) ⟶ F.stage (Nat.succPNat (d + n)))
  /-- The restriction of the ambient multiplication map to ideal-power terms. -/
  termMap : ∀ d n : ℕ, Ideal.AssociatedGraded.stage I A d →
    (terms P n ⟶ terms P (d + n))
  /-- The ambient map is the descent of scalar multiplication along the tower transition. -/
  transition_comp_stageMap : ∀ (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d),
    F.degreeTransition d n ≫ stageMap d n a = (a : A) • 𝟙 _
  /-- The multiplication map on ideal-power terms is the restriction of the ambient map. -/
  termInclusion_comp_stageMap : ∀ (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d),
    termInclusion P n ≫ stageMap d n a =
      termMap d n a ≫ termInclusion P (d + n)

section Construction

/-- The mono evidence used to obtain a normal presentation comes directly from `P`, without
selecting data from a separate existence assertion. -/
theorem Presentation.mono_termInclusion_from_presentation
    {I : Ideal A} {F : PNatInverseSystem C} (P : Presentation I F) (n : ℕ) :
    Mono (termInclusion P n) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (𝟙 (F.stage 1)))
  | succ n => exact (P.isQuotient.1 (Nat.succPNat n)).1

/-- Epimorphy is obtained from the supplied short exact rows and the functor laws. -/
theorem Presentation.epi_degreeTransition_from_presentation
    {I : Ideal A} {F : PNatInverseSystem C} (P : Presentation I F) (d n : ℕ) :
    Epi (F.degreeTransition d n) := by
  obtain ⟨hι, hse⟩ := P.isQuotient.2
  have aux : ∀ (m : ℕ) (hnm : n ≤ m),
      Epi (OrderDualInverseSystem.transitionMap F (Nat.succPNat_mono hnm)) := by
    intro m hnm
    induction m, hnm using Nat.le_induction with
    | base =>
        change Epi (F.map (𝟙 (OrderDual.toDual (Nat.succPNat n))))
        rw [F.map_id]
        infer_instance
    | succ m hnm ih =>
        have hcomp :
            OrderDualInverseSystem.transitionMap F
                (Nat.succPNat_mono (hnm.trans (Nat.le_succ m))) =
              F.stepMap (Nat.succPNat m) ≫
                OrderDualInverseSystem.transitionMap F (Nat.succPNat_mono hnm) :=
          F.map_comp
            (homOfLE (OrderDual.toDual_le_toDual.mpr
              (PNat.lt_succ_self (Nat.succPNat m)).le))
            (homOfLE (OrderDual.toDual_le_toDual.mpr (Nat.succPNat_mono hnm)))
        rw [hcomp]
        exact epi_comp' (hse (Nat.succPNat m)).epi_g ih
  exact aux (d + n) (Nat.le_add_left n d)

variable [HasKernels C] [IsNormalEpiCategory C]

variable [IsNormalMonoCategory C]

end Construction

end CategoryTheory.PNatInverseSystem.IdealPower
