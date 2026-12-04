module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramIntervals
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramSemantics
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval bounds for the period-1024 Gram entries

Each inner product between a scaled multiplier or eta vector at two phases is a
sum of weighted real and imaginary root-of-unity contributions at the cyclic
phase displacement. Dividing by the period times the square of the coefficient
denominator recovers the exact inner product. Summing the enclosing integer
intervals and scaling by the certificate denominator bounds the same entry.
-/

@[expose] public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

open ADMM.RefinedEndpoint
open ADMM.RefinedEndpoint.Data
open Period1024
open scoped BigOperators RealInnerProductSpace

/-- The common integer denominator for exact Gram values, given by the period
times the square of the coefficient denominator. -/
def gramBaseDenominator : ℤ := 1024 * (denominator : ℤ) ^ 2

/-- The common denominator for exact Gram values is strictly positive. -/
theorem gramBaseDenominator_pos : 0 < gramBaseDenominator := by
  norm_num [gramBaseDenominator, denominator]

/-- The exact real contribution of a Fourier factor at displacement `d`, obtained by
weighting the signed cosine and sine contributions by its multiplicity. -/
noncomputable def gramValueTerm (a b : Bool) (d : ℕ) (f : FourierFactor) : ℝ :=
  (modeMultiplicity f : ℝ) *
    ((coefficientRe a b f : ℝ) * (root ((f.mode * d) % 1024)).re +
      (coefficientIm a b f : ℝ) * (root ((f.mode * d) % 1024)).im)

/-- Each integer interval term encloses its actual real root-of-unity expression. -/
theorem gramTerm_contains (a b : Bool) (d : ℕ) (f : FourierFactor) :
    ((gramTerm a b d f).toRat grid).Contains (gramValueTerm a b d f) := by
  have hr := rootBoxes_sound ((f.mode * d) % 1024) (Nat.mod_lt _ (by decide))
  exact IntInterval.contains_scale
    (IntInterval.contains_add
      (IntInterval.contains_scale hr.1 (coefficientRe a b f))
      (IntInterval.contains_scale hr.2 (coefficientIm a b f))) (modeMultiplicity f)

/-- Summing a real-valued observable over the Fourier factor list agrees with
summing it over the coordinates via factor lookup. -/
theorem sum_factor_lookup (f : FourierFactor → ℝ) :
    (fourierFactors.map f).sum = ∑ h : Coordinate, f (factor h) := by
  have h := congrArg List.sum (List.ofFn_getElem_eq_map fourierFactors f)
  have hs : (fourierFactors.map f).sum =
      ∑ i : Fin fourierFactors.length, f fourierFactors[i.val] := by
    simpa only [List.sum_ofFn] using h.symm
  refine hs.trans (Fintype.sum_equiv (finCongr fourierFactors_length) _ _ ?_)
  intro i
  simp [Period1024.factor]

/-- The complex Fourier coefficient at coordinate `h` for the scaled multiplier
when `a` is true and for eta when `a` is false. -/
noncomputable def blockCoefficient (a : Bool) (h : Coordinate) : ℂ :=
  if a then multiplierCoefficient h else etaCoefficient h

/-- The scaled multiplier vector at phase `i` when `a` is true, and the eta vector
at the same phase when `a` is false. -/
noncomputable def gramFamily (a : Bool) (i : Phase) : Ambient :=
  if a then scaledMultiplier i else eta i

/-- The normalized real Fourier product and the integer numerator have exactly
the same coefficients, including the sign of the cross sine term. -/
theorem gramValueTerm_factor (a b : Bool) (i : Phase) (h : Coordinate) :
    Period1024.multiplicity h / Data.period *
      (phase h i * (blockCoefficient b h * star (blockCoefficient a h))).re =
      gramValueTerm a b i.val (factor h) / gramBaseDenominator := by
  have hp : phase h i = root ((mode h * i.val) % 1024) := by
    simpa only [ZMod.natCast_zmod_val] using phase_eq_root h i.val
  have hm : mode h = (factor h).mode := rfl
  cases a <;> cases b <;> simp only [blockCoefficient, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [Complex.gram_product_re] <;>
    simp only [Period1024.etaCoefficient_re, Period1024.etaCoefficient_im,
      Period1024.multiplierCoefficient_re, Period1024.multiplierCoefficient_im] <;>
    rw [hp, hm] <;>
    by_cases hh : (factor h).mode = 512 <;>
    simp [gramValueTerm, gramBaseDenominator, coefficientRe, coefficientIm,
      modeMultiplicity, Period1024.multiplicity, Period1024.mode,
      Data.period, hh] <;> push_cast <;> ring

/-- The real inner product of two selected orbit vectors is the sum of the exact
Fourier contributions at cyclic displacement `j - i` divided by the common base denominator. -/
theorem gramFamily_inner (a b : Bool) (i j : Phase) :
    inner ℝ (gramFamily a i) (gramFamily b j) =
      (fourierFactors.map (gramValueTerm a b (j - i).val)).sum / gramBaseDenominator := by
  have hinner : inner ℝ (gramFamily a i) (gramFamily b j) =
      ∑ h, Period1024.multiplicity h / Data.period *
        (phase h (j - i) * (blockCoefficient b h * star (blockCoefficient a h))).re := by
    cases a <;> cases b <;>
      exact normalized_fourier_inner _ _ i j
  rw [hinner, sum_factor_lookup, Finset.sum_div]
  exact Finset.sum_congr rfl (fun h _ ↦ gramValueTerm_factor a b (j - i) h)

/-- The finite integer Gram computation bounds the actual geometric inner product. -/
theorem gramNumerator_contains (a b : Bool) (i j : Phase) :
    ((gramNumerator a b (j - i).val).toRat gramDenominator).Contains
      (inner ℝ (gramFamily a i) (gramFamily b j)) := by
  have hsum := IntInterval.contains_sum_map fourierFactors (gramTerm a b (j - i).val)
    (gramValueTerm a b (j - i).val) grid (fun f _ ↦ gramTerm_contains a b (j - i).val f)
  have hdiv := IntInterval.contains_divisor hsum gramBaseDenominator gramBaseDenominator_pos
  rw [← gramFamily_inner a b i j] at hdiv
  exact hdiv

end ConsensusADMM.RefinedEndpoint.Certificate
