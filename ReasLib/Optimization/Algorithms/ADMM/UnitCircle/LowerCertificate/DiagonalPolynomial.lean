/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalChebyshevChecks
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegOneToNegThreeQuarters
import ReasLib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# The diagonal certificate polynomial

The checked Chebyshev transform identifies the rational diagonal certificate with
the real polynomial of the start diagonal Laurent quotient minus the fixed margin
`κ`. The first Bernstein certificate therefore shows that the real part of the
quotient at a unit-circle point exceeds `κ` when its real coordinate lies in
`[-1, -3/4]`.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate

set_option maxRecDepth 8192

/-- The 257 integer coefficients computed by the diagonal Chebyshev transform
are the stored diagonal numerators in ascending degree order. -/
theorem diagonalChebPolynomial_eq_ofFn : Data.diagonalChebPolynomial =
    List.ofFn (fun i : Fin 257 ↦ Leaves.diagonalTree.get i) := by
  apply List.eq_ofFn_of_getD _ _ Data.diagonalChebPolynomial_length
    Leaves.diagonalTree.get (fallback := 0)
  intro i hi
  by_cases h0 : i < 8
  · exact Data.diagonalChebPolynomial_getD_lt_eight ⟨i, h0⟩
  by_cases h8 : i < 16
  · have he := Data.diagonalChebCoefficientCheck8To15 ⟨i - 8, by omega⟩
    simpa only [Nat.sub_add_cancel (show 8 ≤ i by omega)] using he
  by_cases h16 : i < 24
  · have he := Data.diagonalChebCoefficientCheck16To23 ⟨i - 16, by omega⟩
    simpa only [Nat.sub_add_cancel (show 16 ≤ i by omega)] using he
  by_cases h24 : i < 32
  · have he := Data.diagonalChebCoefficientCheck24To31 ⟨i - 24, by omega⟩
    simpa only [Nat.sub_add_cancel (show 24 ≤ i by omega)] using he
  by_cases h32 : i < 40
  · have he := Data.diagonalChebCoefficientCheck32To39 ⟨i - 32, by omega⟩
    simpa only [Nat.sub_add_cancel (show 32 ≤ i by omega)] using he
  by_cases h40 : i < 48
  · have he := Data.diagonalChebCoefficientCheck40To47 ⟨i - 40, by omega⟩
    simpa only [Nat.sub_add_cancel (show 40 ≤ i by omega)] using he
  by_cases h48 : i < 56
  · have he := Data.diagonalChebCoefficientCheck48To55 ⟨i - 48, by omega⟩
    simpa only [Nat.sub_add_cancel (show 48 ≤ i by omega)] using he
  by_cases h56 : i < 64
  · have he := Data.diagonalChebCoefficientCheck56To63 ⟨i - 56, by omega⟩
    simpa only [Nat.sub_add_cancel (show 56 ≤ i by omega)] using he
  by_cases h64 : i < 72
  · have he := Data.diagonalChebCoefficientCheck64To71 ⟨i - 64, by omega⟩
    simpa only [Nat.sub_add_cancel (show 64 ≤ i by omega)] using he
  by_cases h72 : i < 80
  · have he := Data.diagonalChebCoefficientCheck72To79 ⟨i - 72, by omega⟩
    simpa only [Nat.sub_add_cancel (show 72 ≤ i by omega)] using he
  by_cases h80 : i < 88
  · have he := Data.diagonalChebCoefficientCheck80To87 ⟨i - 80, by omega⟩
    simpa only [Nat.sub_add_cancel (show 80 ≤ i by omega)] using he
  by_cases h88 : i < 96
  · have he := Data.diagonalChebCoefficientCheck88To95 ⟨i - 88, by omega⟩
    simpa only [Nat.sub_add_cancel (show 88 ≤ i by omega)] using he
  by_cases h96 : i < 104
  · have he := Data.diagonalChebCoefficientCheck96To103 ⟨i - 96, by omega⟩
    simpa only [Nat.sub_add_cancel (show 96 ≤ i by omega)] using he
  by_cases h104 : i < 112
  · have he := Data.diagonalChebChunk13 ⟨i - 104, by omega⟩
    simpa only [Nat.sub_add_cancel (show 104 ≤ i by omega)] using he
  by_cases h112 : i < 120
  · have he := Data.diagonalChebCoefficientCheck112To119 ⟨i - 112, by omega⟩
    simpa only [Nat.sub_add_cancel (show 112 ≤ i by omega)] using he
  by_cases h120 : i < 128
  · have he := Data.diagonalChebCoefficientCheck120To127 ⟨i - 120, by omega⟩
    simpa only [Nat.sub_add_cancel (show 120 ≤ i by omega)] using he
  by_cases h128 : i < 136
  · have he := Data.diagonalChebCoefficientCheck128To135 ⟨i - 128, by omega⟩
    simpa only [Nat.sub_add_cancel (show 128 ≤ i by omega)] using he
  by_cases h136 : i < 144
  · have he := Data.diagonalChebCoefficientCheck136To143 ⟨i - 136, by omega⟩
    simpa only [Nat.sub_add_cancel (show 136 ≤ i by omega)] using he
  by_cases h144 : i < 152
  · have he := Data.diagonalChebCoefficientCheck144To151 ⟨i - 144, by omega⟩
    simpa only [Nat.sub_add_cancel (show 144 ≤ i by omega)] using he
  by_cases h152 : i < 160
  · have he := Data.diagonalChebCoefficientCheck152To159 ⟨i - 152, by omega⟩
    simpa only [Nat.sub_add_cancel (show 152 ≤ i by omega)] using he
  by_cases h160 : i < 168
  · have he := Data.diagonalChebCoefficientCheck160To167 ⟨i - 160, by omega⟩
    simpa only [Nat.sub_add_cancel (show 160 ≤ i by omega)] using he
  by_cases h168 : i < 176
  · have he := Data.diagonalChebCoefficientCheck168To175 ⟨i - 168, by omega⟩
    simpa only [Nat.sub_add_cancel (show 168 ≤ i by omega)] using he
  by_cases h176 : i < 184
  · have he := Data.diagonalChebCoefficientCheck176To183 ⟨i - 176, by omega⟩
    simpa only [Nat.sub_add_cancel (show 176 ≤ i by omega)] using he
  by_cases h184 : i < 192
  · have he := Data.diagonalChebCoefficientCheck184To191 ⟨i - 184, by omega⟩
    simpa only [Nat.sub_add_cancel (show 184 ≤ i by omega)] using he
  by_cases h192 : i < 200
  · have he := Data.diagonalChebCoefficientCheck192To199 ⟨i - 192, by omega⟩
    simpa only [Nat.sub_add_cancel (show 192 ≤ i by omega)] using he
  by_cases h200 : i < 208
  · have he := Data.diagonalChebCoefficientCheck200To207 ⟨i - 200, by omega⟩
    simpa only [Nat.sub_add_cancel (show 200 ≤ i by omega)] using he
  by_cases h208 : i < 216
  · have he := Data.diagonalChebCoefficientCheck208To215 ⟨i - 208, by omega⟩
    simpa only [Nat.sub_add_cancel (show 208 ≤ i by omega)] using he
  by_cases h216 : i < 224
  · have he := Data.diagonalChebCoefficientCheck216To223 ⟨i - 216, by omega⟩
    simpa only [Nat.sub_add_cancel (show 216 ≤ i by omega)] using he
  by_cases h224 : i < 232
  · have he := Data.diagonalChebCoefficientCheck224To231 ⟨i - 224, by omega⟩
    simpa only [Nat.sub_add_cancel (show 224 ≤ i by omega)] using he
  by_cases h232 : i < 240
  · have he := Data.diagonalChebCoefficientCheck232To239 ⟨i - 232, by omega⟩
    simpa only [Nat.sub_add_cancel (show 232 ≤ i by omega)] using he
  by_cases h240 : i < 248
  · have he := Data.diagonalChebCoefficientCheck240To247 ⟨i - 240, by omega⟩
    simpa only [Nat.sub_add_cancel (show 240 ≤ i by omega)] using he
  by_cases h248 : i < 256
  · have he := Data.diagonalChebCoefficientCheck248To255 ⟨i - 248, by omega⟩
    simpa only [Nat.sub_add_cancel (show 248 ≤ i by omega)] using he
  have he := Data.diagonalChebCoefficientCheck256 ⟨i - 256, by omega⟩
  simpa only [Nat.sub_add_cancel (show 256 ≤ i by omega)] using he

/-- At every real argument `x`, the rational diagonal polynomial evaluates to
the real polynomial of the start diagonal Laurent quotient at `x` minus
the fixed margin `ADMM.RefinedEndpoint.Data.kappa`. -/
theorem eval_diagonal_eq_startDiagonalQuotient_sub_kappa (x : ℝ) :
    _root_.Polynomial.Rat.evaluate Data.Diagonal x =
      (realPolynomial Division.startDiagonalQuotient).eval x - (ADMM.RefinedEndpoint.Data.kappa : ℝ) := by
  calc
    _root_.Polynomial.Rat.evaluate Data.Diagonal x =
        _root_.Polynomial.Rat.evaluate
          (_root_.Polynomial.Int.toRational Data.diagonalChebPolynomial) x /
          Leaves.diagonalDenominator := by
      rw [Leaves.diagonalCachedRoundtrip, _root_.Polynomial.Rat.evaluate_scale,
        diagonalChebPolynomial_eq_ofFn]
      simp only [_root_.Polynomial.Int.toRational, List.map_ofFn, Function.comp_def,
        Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
      ring
    _ = _ := (eval_startDiagonalQuotient_sub_kappa x).symm

/-- At a unit-norm point `z` with real part in `[-1, -3/4]`, the real part
of the start diagonal Laurent quotient strictly exceeds the fixed margin `ADMM.RefinedEndpoint.Data.kappa`. -/
theorem kappa_lt_startDiagonal_re_of_mem_first_interval {z : ℂ} (hz : ‖z‖ = 1)
    (hx : z.re ∈ Set.Icc (-1) (-3 / 4)) :
    (ADMM.RefinedEndpoint.Data.kappa : ℝ) <
      (evaluateLaurent Division.startDiagonalQuotient z).re := by
  rw [evaluateLaurent_re _ hz]
  have h := Certificates.Diagonal00.positive hx
  rw [eval_diagonal_eq_startDiagonalQuotient_sub_kappa] at h
  exact sub_pos.mp h

end ADMM.UnitCircle.LowerCertificate
