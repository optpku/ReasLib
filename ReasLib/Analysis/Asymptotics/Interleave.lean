/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import ReasLib.Order.Filter.Interleave
public import ReasLib.Topology.Sequences.Interleave

/-!
# Asymptotic estimates from even and odd subsequences

Big-O bounds along the even and odd indices give a bound on the full sequence
by taking the larger of the two constants. Little-o estimates likewise
combine by using a common tolerance on the two subsequences. Applying the
little-o result to the difference gives the corresponding rule for
asymptotic equivalence.
-/

public section

open Filter

namespace Asymptotics

/- ReasLib/Analysis/Asymptotics/Interleave.lean: Source project DFP-ReasBook-4-32-1,
module ReasLib/Analysis/Asymptotics/Interleave.lean, commit
97fc3553cc6fb479dee214944427c982608e9ba4. -/
/-- Big-O bounds on the even and odd subsequences combine to a Big-O bound on the
whole sequence. -/
theorem IsBigO.of_even_odd {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℕ → E} {g : ℕ → F}
    (heven : (fun n ↦ f (2 * n)) =O[atTop] fun n ↦ g (2 * n))
    (hodd : (fun n ↦ f (2 * n + 1)) =O[atTop] fun n ↦ g (2 * n + 1)) :
    f =O[atTop] g := by
  obtain ⟨Ceven, hCeven⟩ := heven.bound
  obtain ⟨Codd, hCodd⟩ := hodd.bound
  apply IsBigO.of_bound (max Ceven Codd)
  apply eventually_atTop_of_even_odd
  · filter_upwards [hCeven] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left Ceven Codd) (norm_nonneg _))
  · filter_upwards [hCodd] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right Ceven Codd) (norm_nonneg _))

/-- Little-o bounds on the even and odd subsequences combine to a little-o bound on
the whole sequence. -/
theorem IsLittleO.of_even_odd {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℕ → E} {g : ℕ → F}
    (heven : (fun n ↦ f (2 * n)) =o[atTop] fun n ↦ g (2 * n))
    (hodd : (fun n ↦ f (2 * n + 1)) =o[atTop] fun n ↦ g (2 * n + 1)) :
    f =o[atTop] g := by
  rw [isLittleO_iff] at heven hodd ⊢
  intro c hc
  exact eventually_atTop_of_even_odd (heven hc) (hodd hc)

/-- Asymptotic equivalences on the even and odd subsequences combine to an asymptotic
equivalence on the whole sequence. -/
theorem IsEquivalent.of_even_odd {E : Type*} [NormedAddCommGroup E] {f g : ℕ → E}
    (heven : (fun n ↦ f (2 * n)) ~[atTop] fun n ↦ g (2 * n))
    (hodd : (fun n ↦ f (2 * n + 1)) ~[atTop] fun n ↦ g (2 * n + 1)) :
    f ~[atTop] g := by
  rw [IsEquivalent]
  apply IsLittleO.of_even_odd
  · simpa only [Pi.sub_def] using heven.isLittleO
  · simpa only [Pi.sub_def] using hodd.isLittleO

end Asymptotics
