/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-!
# One-Dimensional Local Rings

This module packages the minimal-prime and total-fraction-ring API used for
one-dimensional Noetherian local rings.

@stack 00P9
-/

universe u

open IsLocalRing
open scoped nonZeroDivisors

namespace IsLocalRing.DimensionOne

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end

end IsLocalRing.DimensionOne

namespace IsLocalRing.PrincipalMaximalIdeal

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem exists_nat_ringKrullDim_eq_of_le {d : ℕ}
    (h : ringKrullDim R ≤ d) :
    ∃ n : ℕ, n ≤ d ∧ ringKrullDim R = n := by
  have hbot : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  let n : ℕ := ((ringKrullDim R).unbot hbot).toNat
  have hneTop : (ringKrullDim R).unbot hbot ≠ ⊤ := by
    intro htop'
    exact htop <| by
      simpa [WithBot.coe_unbot] using
        congrArg (fun x : ℕ∞ ↦ (x : WithBot ℕ∞)) htop'
  have hdim : ringKrullDim R = n := by
    have hdim' : ((ringKrullDim R).unbot hbot : WithBot ℕ∞) = n := by
      simpa [n] using
        congrArg (fun x : ℕ∞ ↦ (x : WithBot ℕ∞)) (ENat.natCast_toNat hneTop).symm
    calc
      ringKrullDim R = (ringKrullDim R).unbot hbot :=
        (WithBot.coe_unbot (ringKrullDim R) hbot).symm
      _ = n := hdim'
  exact ⟨n, by simpa [hdim] using h, hdim⟩

omit [IsNoetherianRing R] in
private theorem spanFinrank_maximalIdeal_le_one
    (hprincipal : (maximalIdeal R).IsPrincipal) :
    (maximalIdeal R).spanFinrank ≤ 1 := by
  obtain ⟨x, hx⟩ := hprincipal.principal
  rw [hx]
  calc
    (Ideal.span ({x} : Set R)).spanFinrank ≤ ({x} : Set R).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite {x})
    _ = 1 := by simp

/-- A Noetherian local ring with principal maximal ideal that is not Artinian has Krull
dimension one.  No domain hypothesis is needed. -/
@[stacks 0BHZ "principal maximal ideal gives dimension one"]
theorem krullDim_eq_one_of_not_isArtinian
    (hprincipal : (maximalIdeal R).IsPrincipal) (hnot_artinian : ¬ IsArtinianRing R) :
    ringKrullDim R = 1 := by
  -- Local instance justification (proof-local temporary data): derived from non-Artinianness for this contradiction.
  haveI : Nontrivial R := by
    by_contra h
    -- Local instance justification (proof-local temporary data): negated nontriviality supplies this contradiction instance.
    letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    exact hnot_artinian inferInstance
  have hspan := spanFinrank_maximalIdeal_le_one hprincipal
  have hdim_le : ringKrullDim R ≤ 1 :=
    (ringKrullDim_le_spanFinrank_maximalIdeal (R := R)).trans (by exact_mod_cast hspan)
  obtain ⟨n, hn_le, hdim⟩ := exists_nat_ringKrullDim_eq_of_le hdim_le
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    have hdim_zero : ringKrullDim R = 0 := by simpa [hn_zero] using hdim
    have hdim_le_zero : Ring.KrullDimLE 0 R :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim_zero
    exact hnot_artinian <|
      (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero).2
        ⟨inferInstance, hdim_le_zero⟩
  have hn_one : n = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le with hn_zero | hn_one
    · exact (hn_ne_zero hn_zero).elim
    · exact hn_one
  simpa [hn_one] using hdim

/-- A Noetherian local ring with principal maximal ideal that is not Artinian is regular local.
This is deliberately separate from the dimension statement so consumers can request the exact
conclusion they need. -/
@[stacks 0BHZ "principal maximal ideal gives regularity"]
theorem isRegular_of_not_isArtinian
    (hprincipal : (maximalIdeal R).IsPrincipal) (hnot_artinian : ¬ IsArtinianRing R) :
    IsRegularLocalRing R := by
  have hspan := spanFinrank_maximalIdeal_le_one hprincipal
  have hdim := krullDim_eq_one_of_not_isArtinian hprincipal hnot_artinian
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    ↑(maximalIdeal R).spanFinrank ≤ (1 : WithBot ℕ∞) := by exact_mod_cast hspan
    _ = ringKrullDim R := hdim.symm

end

end IsLocalRing.PrincipalMaximalIdeal
