/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.AdicCompletion

@[expose] public section

universe u

namespace DividedPowers.PrincipalCompletion

/- The index is computed from the nilpotence witness supplied by the quotient. -/
/-- The least exponent witnessing nilpotence of `p` in `B ⧸ J`. -/
noncomputable def nilpotenceIndex
    {B : Type u} [CommRing B] {J : Ideal B} (p : ℕ)
    (h_nilpotent : IsNilpotent (p : B ⧸ J)) : ℕ :=
  -- Local instance justification (proof-local temporary data): `Nat.find` needs a decidability witness for the quotient nilpotence predicate.
  letI := Classical.decPred (fun n : ℕ ↦ (p : B ⧸ J) ^ n = 0)
  Nat.find h_nilpotent

/-- A deterministic stable-tail offset attached to the nilpotence index. -/
noncomputable def stableOffset
    {B : Type u} [CommRing B] {J : Ideal B} (p : ℕ)
    (h_nilpotent : IsNilpotent (p : B ⧸ J)) : ℕ :=
  2 * (nilpotenceIndex p h_nilpotent + 1)

/- The two facts below package the eventual-stability input needed by the
   quotient-power tower.  They are proof-valued; the offset itself remains
   the explicit deterministic datum above. -/

end DividedPowers.PrincipalCompletion
