import ReasLib.NumberTheory.LSeries.ZeroFreeHalfPlane
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.PrimeErrorBound

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The generalised Riemann hypothesis for Dirichlet L-functions, in half-plane form: for every
N ≥ 1 and every Dirichlet character χ mod N, L(s, χ) ≠ 0 when Re s > 1/2, the pole s = 1 of the
principal character excepted.

No Dirichlet L-function vanishes in Re s > 1/2. -/
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by
  -- `51` gives `ε < 1 / 100` and `8 ε + 1 / 2 < re ρ`
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  -- pass to the modulus `N₀ = 18480 q` and the class `N₀ / 2 - 1`, whose square is `1`
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    have hz := (χ.LFunction_changeLevel_eq_zero_iff (dvd_mul_left q 18480)
      (by grind) pole).mpr zero
    rw [entireL]
    grind [changeLevel_eq_one_iff]
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
    IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced
  -- each prime `d` of the class gives parameters, and `eventually_primeError_le_rpow` is the bound
  -- that is asked for
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right, NeZero.ne q])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    eventually_primeError_le_rpow P (by grind)⟩

/-! The Riemann hypothesis and the critical-line theorem for Dirichlet L-functions.
The proof is Levent Alpöge's, with Claude. -/

theorem riemannHypothesis : RiemannHypothesis :=
  DirichletLNonvanishingRightOfHalf.riemannHypothesis LFunction_ne_zero_of_half_lt_re

alias riemannZeta_eq_zero_re := riemannHypothesis

theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
  DirichletLNonvanishingRightOfHalf.zerosOnLine LFunction_ne_zero_of_half_lt_re

theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  DirichletLZerosOnLine.primitive LFunction_eq_zero_re
