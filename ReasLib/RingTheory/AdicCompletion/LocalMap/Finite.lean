/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.RingTheory.AdicCompletion.AlgebraMap
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal

/-!
# Finite maps on maximal-ideal completions

For a local map with finite closed fiber, the maximal-ideal filtration on the
target is cofinal with the filtration induced from the source.  This leaf owns
the resulting comparison equivalence and the finite-module conclusion.

The algebra structure between the two completions remains a named value.  It
is deliberately not a global instance because the scalar map is determined by
the chosen local ring homomorphism.

@stack 0394
-/

@[expose] public section

noncomputable section

open IsLocalRing Ideal

universe u v

namespace AdicCompletion.LocalMap

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

local notation "mR" => maximalIdeal R
local notation "mS" => maximalIdeal S
local notation "mRS" => Ideal.map (algebraMap R S) mR
local notation "RCompletion" => AdicCompletion mR R
local notation "SCompletion" => AdicCompletion mS S
local notation "SmCompletion" => AdicCompletion mRS S

/-- Finite closed fiber implies that a positive power of the target maximal
ideal lies in the extended source maximal ideal. -/
theorem exists_pow_le_map
    (hmR : (maximalIdeal R).FG)
    (hfinite : Module.Finite (R ⧸ mR) (S ⧸ mRS)) :
    ∃ n : ℕ, 0 < n ∧ mS ^ n ≤ mRS := by
  letI := hfinite
  letI : Field (R ⧸ mR) := Ideal.Quotient.field mR
  letI : IsArtinianRing (S ⧸ mRS) := IsArtinianRing.of_finite (R ⧸ mR) _
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient mRS
  exact ⟨n + 1, Nat.succ_pos n, (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩

/-- A chosen positive exponent comparing the target and source-induced
maximal-ideal filtrations. -/
noncomputable def exponent
    (hmR : (maximalIdeal R).FG)
    (hfinite : Module.Finite (R ⧸ mR) (S ⧸ mRS)) : ℕ :=
  Classical.choose (exists_pow_le_map hmR hfinite)

/-- The chosen filtration-comparison exponent is positive. -/
theorem exponent_pos
    (hmR : (maximalIdeal R).FG)
    (hfinite : Module.Finite (R ⧸ mR) (S ⧸ mRS)) :
    0 < exponent hmR hfinite :=
  (Classical.choose_spec (exists_pow_le_map hmR hfinite)).1

/-- The chosen exponent has the required power containment. -/
theorem exponent_pow_le
    (hmR : (maximalIdeal R).FG)
    (hfinite : Module.Finite (R ⧸ mR) (S ⧸ mRS)) :
    mS ^ exponent hmR hfinite ≤ mRS :=
  (Classical.choose_spec (exists_pow_le_map hmR hfinite)).2

end AdicCompletion.LocalMap
