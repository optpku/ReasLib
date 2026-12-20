/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm

section

-- Each contraction uses only the tensor symmetries listed in its `include`.
-- Interchanging the free indices reuses the same identity for the transposed term.
variable {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ)
    (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a)
    (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a)
    (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k)
    (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
    (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a)
    (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l)
    (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
      (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b)

include hcgs hdga1s in
private lemma nf_V0_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b1 * (ig b2 b3 * (dga1 i b2 b0 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dga1 i b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdga1s i c b a, hcgs a j]
  try ring

include hcgs hdgbgs in
private lemma nf_V0_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b1 * (ig b2 b3 * (dgbg i b2 b0 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dgbg i b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdgbgs i c b a, hcgs a j]
  try ring

include higs hcgs hga1s in
private lemma nf_V0_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b1 *
      (ig b2 b3 * (ga1 i b5 b4 * ga1 b2 b0 b5 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * ga1 e r d * ig b e * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_1,
    sum_swap_after_3, sum_swap_after_2, sum_swap_after_4, sum_swap_after_3]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs e b, higs r c, hga1s r e d, hcgs a j]
  try ring

include higs hcgs hgbgs in
private lemma nf_V0_h4 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b1 *
      (ig b2 b3 * (ga1 i b5 b4 * gbg b2 b0 b5 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * gbg e r d * ig b e * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_1,
    sum_swap_after_3, sum_swap_after_2, sum_swap_after_4, sum_swap_after_3]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs e b, higs r c, hgbgs r e d, hcgs a j]
  try ring

include higs hcgs hga1s in
private lemma nf_V0_h5 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b6, ig b0 b1 *
      (ig b2 b3 * (ga1 i b0 b6 * ga1 b2 b6 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * ga1 e r a * ig b d * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_1,
    sum_swap_after_3, sum_swap_after_2, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs d b, higs r c, hga1s r e a, hcgs a j]
  try ring

include higs hcgs hgbgs in
private lemma nf_V0_h6 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b6, ig b0 b1 *
      (ig b2 b3 * (ga1 i b0 b6 * gbg b2 b6 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * gbg e r a * ig b d * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_1,
    sum_swap_after_3, sum_swap_after_2, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs d b, higs r c, hgbgs r e a, hcgs a j]
  try ring

include higs hcgs hfs in
private lemma nf_V0_h7 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b7, ig b0 b1 *
      (ig b2 b3 * (ga1 i b2 b7 * ga1 b7 b0 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * ga1 e r a * ig b d * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3,
    sum_swap_after_2, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs r c, higs d b, hcgs a j, hfs c b]
  try ring

include higs hcgs hfs in
private lemma nf_V0_h8 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b7, ig b0 b1 *
      (ig b2 b3 * (ga1 i b2 b7 * gbg b7 b0 b4 * cg b4 j * f b1 b3))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * gbg e r a * ig b d * ig c r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3,
    sum_swap_after_2, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs r c, higs d b, hcgs a j, hfs c b]
  try ring

include hfs in
private lemma nf_V0_h17 (i j : Fin n) :
    (∑ b12, ∑ b13, ∑ b14, dig i b13 b14 * ga1 b13 b14 b12 * f b12 j) =
      (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

include hfs in
private lemma nf_V0_h19 (i j : Fin n) :
    (∑ b12, ∑ b13, ∑ b14, ig b13 b14 * dga1 i b13 b14 b12 * f b12 j) =
      (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

include hfs in
private lemma nf_V0_h20 (i j : Fin n) :
    (∑ b12, ∑ b13, ∑ b14, ig b13 b14 * dgbg i b13 b14 b12 * f b12 j) =
      (∑ a, ∑ b, ∑ c, dgbg i a b c * f j c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

include hfs in
private lemma nf_V0_h21 (i j : Fin n) :
    (∑ b12, ∑ b15, ∑ b16, ∑ b17, ga1 i b15 b12 * (ig b16 b17 * ga1 b16 b17 b15) * f b12 j) =
      (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga1 i b a * ga1 c d b * ig c d) := by
  refine sum_congr_4 (fun a b c d => ?_)
  rw [hfs a j]
  try ring

include hfs in
private lemma nf_V0_h22 (i j : Fin n) :
    (∑ b12, ∑ b15, ∑ b16, ∑ b17, ga1 i b15 b12 * (ig b16 b17 * gbg b16 b17 b15) * f b12 j) =
      (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga1 i b a * gbg c d b * ig c d) := by
  refine sum_congr_4 (fun a b c d => ?_)
  rw [hfs a j]
  try ring

private lemma nf_V0_h23 (i j : Fin n) :
    (∑ b18, ∑ b19, ∑ b20, dig j b19 b20 * ga1 b19 b20 b18 * f i b18) =
      (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

private lemma nf_V0_h25 (i j : Fin n) :
    (∑ b18, ∑ b19, ∑ b20, ig b19 b20 * dga1 j b19 b20 b18 * f i b18) =
      (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

private lemma nf_V0_h26 (i j : Fin n) :
    (∑ b18, ∑ b19, ∑ b20, ig b19 b20 * dgbg j b19 b20 b18 * f i b18) =
      (∑ a, ∑ b, ∑ c, dgbg j a b c * f i c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

private lemma nf_V0_h27 (i j : Fin n) :
    (∑ b18, ∑ b21, ∑ b22, ∑ b23, ga1 j b21 b18 * (ig b22 b23 * ga1 b22 b23 b21) * f i b18) =
      (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga1 j b a * ga1 c d b * ig c d) := by
  refine sum_congr_4 (fun a b c d => ?_)
  ring

private lemma nf_V0_h28 (i j : Fin n) :
    (∑ b18, ∑ b21, ∑ b22, ∑ b23, ga1 j b21 b18 * (ig b22 b23 * gbg b22 b23 b21) * f i b18) =
      (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga1 j b a * gbg c d b * ig c d) := by
  refine sum_congr_4 (fun a b c d => ?_)
  ring

-- Keep the full jet data in the public interface for callers assembling all blocks.
include higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs
    hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe in
theorem zero_order_vector_correction_normal_form (i j : Fin n) :
    zeroOrderVectorCorrection ig cg f dig ga1 gbg dga1 dgbg i j =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dga1 j b c a * f d e * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dgbg j b c a * f d e * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * ga1 e r d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * gbg e r d * ig b e * ig c r)
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * ga1 e r a * ig b d *
        ig c r))
      + ((-2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * gbg e r a * ig b d *
        ig c r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dga1 i b c a * f d e * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dgbg i b c a * f d e * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * ga1 e r d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * gbg e r d * ig b e * ig c r)
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * ga1 e r a * ig b d *
        ig c r))
      + ((-2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * gbg e r a * ig b d *
        ig c r))
      + (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b)
      + (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b)
      + (-(∑ a, ∑ b, ∑ c, dgbg i a b c * f j c * ig a b))
      + (-(∑ a, ∑ b, ∑ c, dgbg j a b c * f i c * ig a b))
      + (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c)
      + (-(∑ a, ∑ b, ∑ c, dig i a b * f j c * gbg a b c))
      + (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c)
      + (-(∑ a, ∑ b, ∑ c, dig j a b * f i c * gbg a b c))
      + (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga1 j b a * ga1 c d b * ig c d)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, f i a * ga1 j b a * gbg c d b * ig c d))
      + (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga1 i b a * ga1 c d b * ig c d)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, f j a * ga1 i b a * gbg c d b * ig c d)) := by
  conv_lhs =>
    simp only [zeroOrderVectorCorrection, covariantDerivativeConnectionDifference,
      covariantDerivativeDeTurckVectorDifference, deTurckVectorFieldDerivative,
      deTurckVectorFieldDifference]
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination
    - nf_V0_h1 ig cg f dga1 hcgs hdga1s i j +
    nf_V0_h2 ig cg f dgbg hcgs hdgbgs i j -
    nf_V0_h3 ig cg f ga1 higs hcgs hga1s i j +
    nf_V0_h4 ig cg f ga1 gbg higs hcgs hgbgs i j +
    nf_V0_h5 ig cg f ga1 higs hcgs hga1s i j -
    nf_V0_h6 ig cg f ga1 gbg higs hcgs hgbgs i j +
    nf_V0_h7 ig cg f ga1 higs hcgs hfs i j -
    nf_V0_h8 ig cg f ga1 gbg higs hcgs hfs i j -
    nf_V0_h1 ig cg f dga1 hcgs hdga1s j i +
    nf_V0_h2 ig cg f dgbg hcgs hdgbgs j i -
    nf_V0_h3 ig cg f ga1 higs hcgs hga1s j i +
    nf_V0_h4 ig cg f ga1 gbg higs hcgs hgbgs j i +
    nf_V0_h5 ig cg f ga1 higs hcgs hga1s j i -
    nf_V0_h6 ig cg f ga1 gbg higs hcgs hgbgs j i +
    nf_V0_h7 ig cg f ga1 higs hcgs hfs j i -
    nf_V0_h8 ig cg f ga1 gbg higs hcgs hfs j i +
    nf_V0_h17 f dig ga1 hfs i j -
    nf_V0_h17 f dig gbg hfs i j +
    nf_V0_h19 ig f dga1 hfs i j -
    nf_V0_h20 ig f dgbg hfs i j +
    nf_V0_h21 ig f ga1 hfs i j -
    nf_V0_h22 ig f ga1 gbg hfs i j +
    nf_V0_h23 f dig ga1 i j -
    nf_V0_h23 f dig gbg i j +
    nf_V0_h25 ig f dga1 i j -
    nf_V0_h26 ig f dgbg i j +
    nf_V0_h27 ig f ga1 i j -
    nf_V0_h28 ig f ga1 gbg i j

end

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm
