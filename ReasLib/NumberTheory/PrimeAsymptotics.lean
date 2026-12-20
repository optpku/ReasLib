/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.PrimeInterval
import ReasLib.Analysis.Asymptotics.PowerLog

/-!
# Chebyshev errors and primes in varying intervals

The transfer from ψ to θ, the weighted prime count in a moving window
and the resulting gap estimate apply both to the prime number theorem
and to bounds obtained from a zero-free region.
-/

open Asymptotics Filter Real Set
open scoped Chebyshev

namespace Chebyshev

/-- Transfer a bound for ψ to θ whenever the scale dominates the
contribution from higher prime powers. -/
theorem theta_sub_id_isLittleO_of_psi {g : ℝ → ℝ}
    (hψ : (ψ - id) =o[atTop] g) (hg : Real.sqrt =o[atTop] g) :
    (θ - id) =o[atTop] g := by
  refine (hψ.sub (isBigO_psi_sub_theta_sqrt.trans_isLittleO hg)).congr ?_ (fun _ ↦ rfl)
  intro x
  simp only [Pi.sub_apply, id_eq]
  ring

end Chebyshev

/-- At every exponent greater than one half, the first and second
Chebyshev functions give equivalent error bounds. -/
theorem Chebyshev.theta_iff_psi_isLittleO_rpow {q : ℝ} (hq : 1 / 2 < q) :
    ((θ - id) =o[atTop] fun x : ℝ ↦ x ^ q) ↔ ((ψ - id) =o[atTop] fun x : ℝ ↦ x ^ q) := by
  have hs : Real.sqrt =o[atTop] fun x : ℝ ↦ x ^ q := by
    rw [show Real.sqrt = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) from funext sqrt_eq_rpow]
    exact Real.isLittleO_rpow_of_lt hq
  refine ⟨fun h ↦ ?_, fun h ↦ Chebyshev.theta_sub_id_isLittleO_of_psi h hs⟩
  exact ((Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).add h).congr
    (by intro x; simp only [Pi.sub_apply]; ring) (fun _ ↦ rfl)

theorem tendsto_nth_prime_atTop : Tendsto nth_prime atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- The two endpoint errors give both the weighted prime count and a
prime in each sufficiently late window. -/
theorem Chebyshev.theta_increment_of_isLittleO {g h : ℝ → ℝ}
    (he : (θ - id) =o[atTop] g) (hp : ∀ᶠ x in atTop, 0 < h x)
    (hh : g =O[atTop] h) (hs : (fun x ↦ g (x + h x)) =O[atTop] h) :
    (fun x ↦ θ (x + h x) - θ x) ~[atTop] h ∧
    ∀ᶠ x in atTop, HasPrimeInInterval x (h x) := by
  have hi := he.isEquivalent_increment hp hh hs
  exact ⟨hi, (hi.eventually_pos hp).mono fun x hx ↦
    (HasPrimeInInterval.iff_theta_lt _ _).mpr (sub_pos.mp hx)⟩

/-- A little-o bound for θ transfers to consecutive gaps at every positive
scale dominated at both ends of the intervals used to test the gaps. -/
theorem Chebyshev.prime_gap_isLittleO_of_theta {g : ℝ → ℝ}
    (he : (θ - id) =o[atTop] g) (hg : ∀ᶠ x in atTop, 0 < g x)
    (hs : ∀ {u : ℝ → ℝ}, (∀ᶠ x in atTop, 0 < u x) → g =O[atTop] u →
      (fun x ↦ g (x + u x)) =O[atTop] u) :
    (fun n ↦ (nth_prime_gap n : ℝ)) =o[atTop] fun n ↦ g (nth_prime n) := by
  apply isLittleO_iff.mpr
  intro ε hε
  have hp := hg.mono fun x hx ↦ mul_pos hε hx
  have ho : g =O[atTop] fun x ↦ ε * g x :=
    (isBigO_const_mul_right_iff hε.ne').mpr (isBigO_refl _ _)
  have hi := (theta_increment_of_isLittleO he hp ho (hs hp ho)).2
  have ht : Tendsto (fun n : ℕ ↦ (nth_prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nth_prime_atTop
  filter_upwards [ht.eventually hi, ht.eventually hg] with n hn hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp.le]
  exact (HasPrimeInInterval.iff_gap_le n _).mp hn
