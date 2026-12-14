import ReasLib.NumberTheory.LSeries.DirichletZeros
import ReasLib.NumberTheory.LSeries.ZeroSymmetry

/-! Deduce critical-line statements from half-plane nonvanishing. -/
open DirichletCharacter

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Assume h: no Dirichlet L-function vanishes in Re s > 1/2 (the pole at s = 1 excepted). Then GRH
holds: for χ of any modulus, every zero of L(s, χ) with 0 < Re s < 1 has Re s = 1/2. -/
lemma DirichletLNonvanishingRightOfHalf.zerosOnLine
    (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine :=
  fun N _ χ ↦ by
    unfold DirichletCharacter.ZerosOnLine
    grind [h N, Complex.one_re, Complex.sub_re, → LFunction_one_sub_eq_zero,
      Complex.ext_iff, DirichletCharacter.gammaFactor, Complex.Gammaℝ_ne_zero_of_re_pos]

/-- Assume h: no Dirichlet L-function vanishes in Re s > 1/2 (the pole at s = 1 excepted). Then
the Riemann hypothesis holds: every zero s ≠ 1 of ζ other than −2, −4, … has Re s = 1/2. -/
lemma DirichletLNonvanishingRightOfHalf.riemannHypothesis
    (h : DirichletLNonvanishingRightOfHalf) : RiemannHypothesis := fun s ↦ by
  obtain _ := h 1 1 s, h 1 1 (1 - s), @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero, completedRiemannZeta_one_sub, Complex.Gammaℝ_eq_zero_iff]
