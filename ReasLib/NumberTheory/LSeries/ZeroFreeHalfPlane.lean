/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.NumberTheory.LSeries.DirichletZeros
import ReasLib.NumberTheory.LSeries.ZeroSymmetry
import ReasLib.NumberTheory.LSeries.ZetaZeros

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

/-- The trivial character modulo one recovers zeta in the open critical strip. -/
theorem DirichletLZerosOnLine.zeta (h : DirichletLZerosOnLine) {s : ℂ}
    (hs : s.re ∈ Set.Ioo (0 : ℝ) 1) (hz : riemannZeta s = 0) : s.re = 1 / 2 :=
  h 1 1 s hs.1 hs.2 (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)

/-- Every nontrivial zeta zero lies in the open strip by the functional equation. -/
theorem DirichletLZerosOnLine.riemannHypothesis (h : DirichletLZerosOnLine) :
    RiemannHypothesis :=
  fun _ hz ht _ ↦ h.zeta (riemannZeta.re_mem_Ioo_of_zero_of_not_trivial hz ht) hz
