/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Order.Filter.Prod
public import Mathlib.Topology.NhdsWithin
public import ReasLib.Analysis.SpecialFunctions.KernelQuadrature
import ReasLib.Analysis.OneVariable.RiemannSum
import ReasLib.Analysis.SumIntegralComparisons
import ReasLib.MeasureTheory.Integral.ChangeOfVariables

/-!
# Vogel's quadrature error estimates for power-law kernel moments

The checks record the tail and step error estimates for right-endpoint quadrature of
`u^s / (1 + u^p)^j`, including the logarithmic correction at `s = -1`.
-/

open MeasureTheory
open scoped Asymptotics BigOperators Interval Topology

namespace KernelMoment

/- vogel | Chap07.Prop_7_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_19
For `s > 0` and `jp > s + 1`, the right-endpoint quadrature error decomposes as
`O((nh)^(s - jp + 1)) + O(h)` as `n → ∞`, `h → 0+`, and `nh → ∞` along a joint filter.
-/
#check (_root_.KernelMoment.quadratureApproxPos :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hs : 0 < s)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    ∃ rTail rStep : ℕ × ℝ → ℝ,
      rTail =O[l] (fun x ↦ ((x.1 : ℝ) * x.2) ^ (s - (j : ℝ) * p + 1)) ∧
      rStep =O[l] (fun x ↦ x.2) ∧
      ∀ᶠ x in l, quadratureSum p j s x.1 x.2 - KernelMoment.integral p j s = rTail x + rStep x)

/- Proposition 7.19 (1), packaged as a single Big-O estimate for the
quadrature error. -/
#check (_root_.KernelMoment.quadratureApproxPos_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hs : 0 < s)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    (fun x ↦ quadratureSum p j s x.1 x.2 - KernelMoment.integral p j s) =O[l]
      (fun x ↦ ‖((x.1 : ℝ) * x.2) ^ (s - (j : ℝ) * p + 1)‖ + ‖x.2‖))

/- Proposition 7.19 (2). For `-1 < s ≤ 0` and `jp > s + 1`, the right-endpoint quadrature
error decomposes as `O((nh)^(s - jp + 1)) + O(h^(s + 1))` under the same joint grid limits. -/
#check (_root_.KernelMoment.quadratureApproxNonpos :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hsLower : -1 < s)
    (hsUpper : s ≤ 0)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    ∃ rTail rStep : ℕ × ℝ → ℝ,
      rTail =O[l] (fun x ↦ ((x.1 : ℝ) * x.2) ^ (s - (j : ℝ) * p + 1)) ∧
      rStep =O[l] (fun x ↦ x.2 ^ (s + 1)) ∧
      ∀ᶠ x in l, quadratureSum p j s x.1 x.2 - KernelMoment.integral p j s = rTail x + rStep x)

/- Proposition 7.19 (2), packaged as a single Big-O estimate for the
quadrature error. -/
#check (_root_.KernelMoment.quadratureApproxNonpos_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hsLower : -1 < s)
    (hsUpper : s ≤ 0)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    (fun x ↦ quadratureSum p j s x.1 x.2 - KernelMoment.integral p j s) =O[l]
      (fun x ↦ ‖((x.1 : ℝ) * x.2) ^ (s - (j : ℝ) * p + 1)‖ + ‖x.2 ^ (s + 1)‖))

/- Proposition 7.19 (3). For `s = -1` and `jp > 0`, the finite quadrature plus `log h`
is `O(1)` under the same joint grid limits. -/
#check (_root_.KernelMoment.quadratureApproxNegOne :
  ∀ {l : Filter (ℕ × ℝ)} {p : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    ∃ r : ℕ × ℝ → ℝ,
      r =O[l] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ x in l, quadratureSum p j (-1 : ℝ) x.1 x.2 + Real.log x.2 = r x)

/- Proposition 7.19 (3), packaged as a direct Big-O estimate for the
quadrature error. -/
#check (_root_.KernelMoment.quadratureApproxNegOne_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    (fun x ↦ quadratureSum p j (-1 : ℝ) x.1 x.2 + Real.log x.2) =O[l] (fun _ ↦ (1 : ℝ)))

/- The kernel identities and estimates, and the general integral and quadrature bounds. -/

#check (_root_.KernelMoment.quadratureSum_eq_sumRangeSeries :
  ∀ (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ),
    quadratureSum p j s n h =
      ∑ k ∈ Finset.range n, h * integrand p j s (((k + 1 : ℕ) : ℝ) * h))

#check (_root_.KernelMoment.integrand_le_rpow_tail :
  ∀ {p s u : ℝ} {j : ℕ}
    (hp : 0 < p) (hu : 1 ≤ u),
    integrand p j s u ≤ u ^ (s - (j : ℝ) * p))

#check (_root_.KernelMoment.integrand_nonneg :
  ∀ {p s u : ℝ} {j : ℕ} (hu : 0 < u),
    0 ≤ integrand p j s u)

#check (_root_.KernelMoment.integrand_le_rpow_local :
  ∀ {p s u : ℝ} {j : ℕ} (hu : 0 < u),
    integrand p j s u ≤ u ^ s)

#check (_root_.KernelMoment.integrandAntitoneOn_Ioi_nonpos :
  ∀ {p s : ℝ} {j : ℕ}
    (hp : 0 < p) (hsUpper : s ≤ 0),
    AntitoneOn (integrand p j s) (Set.Ioi 0))

#check (_root_.KernelMoment.quadratureTail_isBigO_power :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hp : 0 < p)
    (_hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    (fun x ↦
      quadratureSum p j s x.1 x.2 -
        quadratureSeries p j s x.2) =O[l]
      (fun x ↦ ((x.1 : ℝ) * x.2) ^ (s - (j : ℝ) * p + 1)))

#check (_root_.AntitoneOn.tsum_sub_integral_Ioi_zero_bounds :
  ∀ {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn φ (Set.Ioi (0 : ℝ)))
    (hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ t),
    0 ≤ (∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ∧
      ((∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ≤ φ 0))

#check (_root_.MeasureTheory.integrableOn_Ioi_zero_affine :
  ∀ {f : ℝ → ℝ} {h a : ℝ}
    (hh : 0 < h) (hintTail : IntegrableOn f (Set.Ioi (a * h))),
    IntegrableOn (fun t ↦ h * f ((t + a) * h)) (Set.Ioi (0 : ℝ)))

#check (_root_.MeasureTheory.integral_Ioi_zero_affine :
  ∀ {f : ℝ → ℝ} {h a : ℝ}
    (hh : 0 < h) (_hintTail : IntegrableOn f (Set.Ioi (a * h))),
    ∫ t in Set.Ioi (0 : ℝ), h * f ((t + a) * h) = ∫ u in Set.Ioi (a * h), f u)

#check (_root_.KernelMoment.integrandDeriv : ℝ → ℕ → ℝ → ℝ → ℝ)

#check (_root_.KernelMoment.integrandDeriv_def :
  ∀ (p : ℝ) (j : ℕ) (s u : ℝ),
    integrandDeriv p j s u =
      u ^ (s - 1) * (s + (s - (j : ℝ) * p) * u ^ p) / (1 + u ^ p) ^ (j + 1))

#check (_root_.KernelMoment.integrandContinuousAt_zero_pos :
  ∀ {p s : ℝ} {j : ℕ} (hp : 0 < p) (hs : 0 < s),
    ContinuousAt (fun u : ℝ ↦ integrand p j s u) 0)

#check (_root_.KernelMoment.scaledIntegrandIntegral_eq_integral :
  ∀ {p s h : ℝ} {j : ℕ}
    (hh : 0 < h),
    ∫ t in Set.Ioi (0 : ℝ), h * integrand p j s (t * h) = KernelMoment.integral p j s)

#check (_root_.KernelMoment.integrandDeriv_eq_split :
  ∀ {p s u : ℝ} {j : ℕ} (hu : 0 < u),
    integrandDeriv p j s u =
      s * u ^ (s - 1) / (1 + u ^ p) ^ j -
        ((j : ℝ) * p) * u ^ (s + p - 1) / (1 + u ^ p) ^ (j + 1))

#check (_root_.KernelMoment.integrand_hasDerivAt_pos :
  ∀ {p s u : ℝ} {j : ℕ} (hu : 0 < u),
    HasDerivAt (fun x : ℝ ↦ x ^ s / (1 + x ^ p) ^ j)
      (integrandDeriv p j s u) u)

#check (_root_.KernelMoment.integrandDerivIntegrableOn_Ioi_pos :
  ∀ {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1) (hs : 0 < s),
    IntegrableOn (fun u ↦ integrandDeriv p j s u) (Set.Ioi (0 : ℝ)))

#check (_root_.ReasLib.OneVariable.rightEndpointCellError_le_mul_integral_norm_deriv :
  ∀ {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b),
    ‖(b - a) * f b - ∫ x in a..b, f x‖ ≤ (b - a) * ∫ x in a..b, ‖f' x‖)

#check (_root_.KernelMoment.quadratureSeriesGap_pos_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hs : 0 < s)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0))),
    (fun x ↦ quadratureSeries p j s x.2 - KernelMoment.integral p j s) =O[l] (fun x ↦ x.2))

#check (_root_.KernelMoment.quadratureSeriesGap_nonpos_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p s : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p - s - 1)
    (hsLower : -1 < s)
    (hsUpper : s ≤ 0)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0))),
    (fun x ↦ quadratureSeries p j s x.2 - KernelMoment.integral p j s) =O[l] (fun x ↦ x.2 ^ (s + 1)))

#check (_root_.KernelMoment.quadratureTail_negOne_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p)
    (hn : Filter.Tendsto Prod.fst l Filter.atTop)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0)))
    (hnh : Filter.Tendsto (fun x ↦ (x.1 : ℝ) * x.2) l Filter.atTop),
    (fun x ↦
      quadratureSum p j (-1 : ℝ) x.1 x.2 -
        quadratureSeries p j (-1 : ℝ) x.2) =O[l]
      (fun _ ↦ (1 : ℝ)))

#check (_root_.KernelMoment.quadratureSeriesLogGap_isBigO :
  ∀ {l : Filter (ℕ × ℝ)} {p : ℝ} {j : ℕ}
    (hDecay : 0 < (j : ℝ) * p)
    (hh : Filter.Tendsto Prod.snd l (nhdsWithin (0 : ℝ) (Set.Ioi 0))),
    (fun x ↦ quadratureSeries p j (-1 : ℝ) x.2 + Real.log x.2) =O[l] (fun _ ↦ (1 : ℝ)))

end KernelMoment
