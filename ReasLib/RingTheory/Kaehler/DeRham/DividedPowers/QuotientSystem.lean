/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.DividedPowers.AdicCompletion
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Shifted principal-power quotient stages for crystalline differentials

For a principal ideal `(p)` in a ring `D`, the index map
`CrystallineOmega.stageOffset` sends the positive index `e` to `e + 2 * n`,
discarding the first `2 * n` stages. The file defines the ideal `(p)^(e + 2 * n)`
at that shifted stage and the corresponding quotient map from `D`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory KaehlerDifferential.DeRham

universe u v

namespace CrystallineOmega

/-- The positive index obtained by removing an initial segment of length `2 * n`. -/
def stageOffset (n : ℕ) (e : ℕ+) : ℕ+ :=
  ⟨(e : ℕ) + 2 * n, Nat.lt_of_lt_of_le e.pos (Nat.le_add_right (e : ℕ) (2 * n))⟩

variable {A : Type u} [CommRing A] {D : Type v} [CommRing D]
variable (f : A →+* D) {J : Ideal D} (γ : DividedPowers J) (p n : ℕ)
variable (hpow : Ideal.span {(p : D)} ^ n ≤ J)

/-- The principal ideal power at a shifted positive stage. -/
private abbrev stageIdeal (e : ℕ+) : Ideal D :=
  Ideal.span {(p : D)} ^ ((stageOffset n e : ℕ+) : ℕ)

/-- The quotient ring homomorphism at a shifted positive stage. -/
private abbrev stageQuotient (e : ℕ+) : D →+* D ⧸ stageIdeal p n e :=
  Ideal.Quotient.mk (stageIdeal p n e)

end CrystallineOmega
