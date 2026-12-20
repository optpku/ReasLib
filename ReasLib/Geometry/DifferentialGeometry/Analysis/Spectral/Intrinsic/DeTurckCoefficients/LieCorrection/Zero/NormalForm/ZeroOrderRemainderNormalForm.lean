/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Curvature
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.MetricDerivativeBlock
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ConnectionSquareBlock
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.MixedBackgroundConnectionBlock
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.BackgroundDeTurckConnectionBlock
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ZeroOrderCorrection
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ZeroOrderVectorCorrection
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.FirstDerivativeRemainder

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm

section

-- Each contraction uses only the tensor symmetries listed in its `include`.
-- Interchanging the free indices reuses the same identity for the transposed term.
variable {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b)

private lemma rz1_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg j i b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hcgs hcol in
private lemma rz1_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * (ig b0 b6 * ig b7 b1 * dg j b6 b7) *
      f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 *
    (ig b0 b6 * ig b7 b1 * dg j b6 b7) * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg j i b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
        ig b3 b4) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4,
      sum_swap_after_6, sum_swap_after_5, sum_swap_after_6]
    refine sum_congr_6 (fun b1 b2 b3 b4 b5 b7 => ?_)
    rw [show (∑ b6, ∑ b0, cg i b0 * (ig b0 b6 * ig b7 b1 * dg j b6 b7) * f b1 b2 * gb b3 b4 b5 * ig
      b2 b5 * ig b3 b4) = (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      (ig b7 b1 * dg j b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4)) from Finset.sum_congr
      rfl (fun b6 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => ig b7 b1 * dg j b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) i
  rw [hstep]
  exact rz1_h1' ig f dg gb i j

include hcgs hcol hdige in
private lemma rz1 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * dig j a b * f b c * gb d e r * ig c r * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
  conv_lhs => simp only [hdige, Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]
  linear_combination - rz1_h1 ig cg f dg gb hcgs hcol i j

private lemma rz2_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 i * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) := by
  simp only [Finset.mul_sum]
  refine sum_congr_4 (fun a b c d => ?_)
  ring

include hcgs hcol in
private lemma rz2_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
      ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 i * ig b3 b4) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b1 b2 b3 b4 => ?_)
    rw [show (∑ b5, ∑ b0, cg i b0 * dig j b1 b2 * f b1 b3 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5))
      * ig b3 b4) = (∑ b5, ∑ b0, cg b0 i * ig b0 b5 *
      ((1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4)) from Finset.sum_congr rfl
      (fun b5 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b5 => (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4) i
  rw [hstep]
  exact rz2_h1' ig f dig gb i j

include hcgs hcol hga1e in
private lemma rz2 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz2_h1 ig cg f dig gb hcgs hcol i j

include higs in
private lemma rz3_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * (ig b1 b5 * ig b6 b2 * dg j b5 b6) * f b1
      b3 * gbg b2 b4 b0 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_5,
    sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_4]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [higs d b]
  try ring

include higs hdige in
private lemma rz3 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * gbg c e a * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)) := by
  conv_lhs => simp only [hdige, Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]
  linear_combination - rz3_h1 ig cg f dg gbg higs i j

private lemma rz4_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * ga1 b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_2, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  ring

include hcgs hcol in
private lemma rz4_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * ga1 b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4,
      sum_swap_after_5]
    refine sum_congr_5 (fun b1 b2 b3 b4 b5 => ?_)
    rw [show (∑ b6, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) i
  rw [hstep]
  exact rz4_h1' ig f ga1 gb i j

include hcgs hcol hga1e in
private lemma rz4 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * ga1 e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * ga1 e r d * ig b e * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb j d l)) * ga1
        e r d * ig b e * ig c r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hga1e j d a]
  conv_lhs => rw [h1]; simp only [Finset.mul_sum, Finset.sum_mul]
  linear_combination rz4_h1 ig cg f ga1 gb hcgs hcol i j

private lemma rz5_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * gbg b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) := by
  simp only [Finset.mul_sum]
  refine sum_congr_5 (fun a b c d e => ?_)
  ring

include hcgs hcol in
private lemma rz5_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * gbg b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4,
      sum_swap_after_5]
    refine sum_congr_5 (fun b1 b2 b3 b4 b5 => ?_)
    rw [show (∑ b6, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) i
  rw [hstep]
  exact rz5_h1' ig f gbg gb i j

include hcgs hcol hga1e in
private lemma rz5 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * gbg e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b
        e)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz5_h1 ig cg f gbg gb hcgs hcol i j

include higs hfs in
private lemma rz6_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b
        d * ig c s * ig e r) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_1, sum_swap_after_3, sum_swap_after_4]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hfs c b, higs r e]
  try ring

include higs hfs hga1e in
private lemma rz6 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * ga1 e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c s * ig e r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * ga1 e r a * ig c e * ig d r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l)) * ga1
        e r a * ig c e * ig d r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hga1e j d b]
  conv_lhs => rw [h1]; simp only [Finset.mul_sum, Finset.sum_mul]
  linear_combination rz6_h1 ig cg f ga1 gb higs hfs i j

private lemma rz7_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b
        e * ig c r * ig d s) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_5, sum_swap_after_4]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  ring

include hga1e in
private lemma rz7 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * gbg e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b e * ig c r * ig d s)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz7_h1 ig cg f gbg gb i j

include hfs hga1s in
private lemma rz8_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_1, sum_swap_after_4, sum_swap_after_3, sum_swap_after_4]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hfs c b, hga1s e d a]
  try ring

include hfs hga1s hga1e in
private lemma rz8 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * ga1 e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c r * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * ga1 e r a * ig b d * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb j d l)) * ga1
        e r a * ig b d * ig c r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hga1e j d e]
  conv_lhs => rw [h1]; simp only [Finset.mul_sum, Finset.sum_mul]
  linear_combination rz8_h1 ig cg f ga1 gb hfs hga1s i j

include higs hgbgs in
private lemma rz9_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_5, sum_swap_after_4, sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [higs s e, hgbgs s r a]
  try ring

include higs hgbgs hga1e in
private lemma rz9 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * gbg e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b d * ig c r * ig e s)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz9_h1 ig cg f gbg gb higs hgbgs i j

include higs hfs in
private lemma rz10_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1 b3
      * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, sum_swap_after_3, sum_swap_after_2, sum_swap_after_4, sum_swap_after_3]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hfs b a, higs r d]
  try ring

include higs hcgs hfs hcol in
private lemma rz10_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1
        b3 * ig b2 b5 * ig b4 b6) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4,
      sum_swap_after_5, sum_swap_after_6]
    refine sum_congr_6 (fun b1 b2 b3 b4 b5 b6 => ?_)
    rw [show (∑ b7, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6
      * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b7, ∑ b0, cg b0 i * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)
      i
  rw [hstep]
  exact rz10_h1' ig f gb higs hfs i j

include higs hcgs hfs hcol hga1e in
private lemma rz10 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig c r * ig
      e s) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz10_h1 ig cg f gb higs hcgs hfs hcol i j

include higs hfs in
private lemma rz11_h1' (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1 b3
      * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, sum_swap_after_3, sum_swap_after_2, sum_swap_after_4, sum_swap_after_3]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hfs b a, higs r c]
  try ring

include higs hcgs hfs hcol in
private lemma rz11_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1
        b3 * ig b2 b6 * ig b4 b5) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4,
      sum_swap_after_5, sum_swap_after_6]
    refine sum_congr_6 (fun b1 b2 b3 b4 b5 b6 => ?_)
    rw [show (∑ b7, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6
      * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b7, ∑ b0, cg b0 i * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)
      i
  rw [hstep]
  exact rz11_h1' ig f gb higs hfs i j

include higs hcgs hfs hcol hga1e in
private lemma rz11 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig c s * ig
      e r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz11_h1 ig cg f gb higs hcgs hfs hcol i j

include higs hdgs2 hgbgs in
private lemma rz12_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2, sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hdgs2 j c b, hgbgs s r a, higs d b]
  try ring

include higs hdgs2 hgbgs in
private lemma rz12_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2, sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hdgs2 b c j, hgbgs s r a, higs d b]
  try ring

include higs hgbgs in
private lemma rz12_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hgbgs s r a, higs d c]
  try ring

include higs hdgs2 hgbgs hgbe in
private lemma rz12 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b d * ig c r * ig
      e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c
        d * ig e s)) := by
  conv_lhs => simp only [hgbe, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination rz12_h1 ig cg f dg gbg higs hdgs2 hgbgs i j + rz12_h2 ig cg f dg gbg higs hdgs2
    hgbgs i j - rz12_h3 ig cg f dg gbg higs hgbgs i j

include higs hgbgs in
private lemma rz13_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hgbgs s r a, higs d b]
  try ring

include higs hdgs2 hgbgs in
private lemma rz13_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2, sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hdgs2 b c j, hgbgs s r a, higs d c]
  try ring

include higs hgbgs in
private lemma rz13_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_5]
  refine sum_congr_7 (fun a b c d e r s => ?_)
  rw [hgbgs s r a, higs d b]
  try ring

include higs hdgs2 hgbgs hgbe in
private lemma rz13 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b e * ig c r * ig
      d s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c
        r * ig e s))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d
        * ig e s) := by
  conv_lhs => simp only [hgbe, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination rz13_h1 ig cg f dg gbg higs hgbgs i j + rz13_h2 ig cg f dg gbg higs hdgs2 hgbgs i j
    - rz13_h3 ig cg f dg gbg higs hgbgs i j

private lemma rz29_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b5 * gb b3 b4 b5)) * ig b1 b3 * ig b2 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d *
        ig c e) := by
  simp only [Finset.mul_sum]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hga1e in
private lemma rz29 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ga1 d e a * ig b d * ig c e) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d *
        ig c e)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz29_h1 ig f dg gb i j

private lemma rz32_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig i b2 b3 * gb b0 b1 b3) * f j b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1]
  refine sum_congr_4 (fun a b c d => ?_)
  ring

include higs in
private lemma rz32_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb i b0 b1 b3) * f j b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_2]
  refine sum_congr_4 (fun a b c d => ?_)
  rw [higs d c]
  try ring

include higs hdga1e in
private lemma rz32 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d))
      + ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d)) := by
  conv_lhs => simp only [hdga1e, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
    Finset.sum_add_distrib]
  linear_combination rz32_h1 ig f dig gb i j + rz32_h2 ig f dgb higs i j

include higs in
private lemma rz34_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg i b3 b4 * f j b2 * ga0 b0 b1 b2) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_1, sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [higs d a]
  try ring

include higs hdige in
private lemma rz34 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga0 a b c) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e)) := by
  conv_lhs => simp only [hdige, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  linear_combination - rz34_h1 ig f dg ga0 higs i j

private lemma rz35_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, dig i b0 b1 * f j b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d) := by
  simp only [Finset.mul_sum]
  refine sum_congr_4 (fun a b c d => ?_)
  ring

include hga1e in
private lemma rz35 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum]
  linear_combination rz35_h1 ig f dig gb i j

include higs in
private lemma rz36_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg i b4 b5 * f b0 b2 * gb b1 b3 j *
      ig b2 b3) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_4,
    sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs c a]
  try ring

include higs hdige in
private lemma rz36 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d
        r)) := by
  conv_lhs => simp only [hdige, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  linear_combination - rz36_h1 ig f dg gb higs i j

include hga0s in
private lemma rz42_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * ((1 / 2 : ℝ) * (ig b1 b4 * gb j b3 b4)) *
      ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c e) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_1]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hga0s c b a]
  try ring

include hga0s hga1e in
private lemma rz42 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga0 b c a * ga1 j d b * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c
        e)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz42_h1 ig f ga0 gb hga0s i j

include higs hdgs2 in
private lemma rz43_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg j b4 b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_1]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdgs2 j b a, higs d a, higs e b]
  try ring

include higs hdgs2 in
private lemma rz43_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b3 b4 j * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a j b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3, sum_swap_after_2,
    sum_swap_after_1]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdgs2 a b j, higs d a, higs e b]
  try ring

include higs hga0s in
private lemma rz43_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b4 j b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a j b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_3,
    sum_swap_after_2, sum_swap_after_1, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hga0s e d c, higs e b, higs d a]
  try ring

include higs hdgs2 hga0s hgbe in
private lemma rz43 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
  conv_lhs => simp only [hgbe, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination rz43_h1 ig f dg ga0 higs hdgs2 i j + rz43_h2 ig f dg ga0 higs hdgs2 i j - rz43_h3 ig
    f dg ga0 higs hga0s i j

include hfs in
private lemma rz46_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b4 * gb i j b4)) * ga1 b2 b3 b1 *
      ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hfs b a]
  try ring

include hfs hga1e in
private lemma rz46 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b * ga1 i j a * ga1 c d b * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b * ga1 i j a * ga1 c d b * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f a b * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i j l)) * ga1 c d b * ig c
        d) := by
    refine sum_congr_4 (fun a b c d => ?_)
    rw [hga1e i j a]
  conv_lhs => rw [h1]; simp only [Finset.mul_sum, Finset.sum_mul]
  linear_combination rz46_h1 ig f ga1 gb hfs i j

include hfs in
private lemma rz47_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b3 b5)) * gb i j
      b4 * ig b1 b4 * ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r *
        ig d e) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hfs b a]
  try ring

include hfs hga1e in
private lemma rz47 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r *
        ig d e)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz47_h1 ig f gb hfs i j

private lemma rz48_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) * gb i
      b4 j * ig b0 b2 * ig b1 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hga1e in
private lemma rz48 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e *
        ig c r)) := by
  conv_lhs => simp only [hga1e, Finset.mul_sum, Finset.sum_mul]
  linear_combination rz48_h1 ig f gb i j

include higs hdgs2 in
private lemma rz50_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b2 j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hdgs2 i a j, higs b a]
  try ring

include higs in
private lemma rz50_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [higs b a]
  try ring

include higs hdgs2 hgbe in
private lemma rz50 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i c j + dg j c i - dg c i j) * gb d e r * ig a c *
        ig b r * ig d e) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hgbe i j c]
  conv_lhs => rw [h1]; simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination rz50_h1 ig f dg gb higs hdgs2 i j + rz50_h1 ig f dg gb higs hdgs2 j i - rz50_h3 ig f
    dg gb higs i j

private lemma rz51_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hdgs2 in
private lemma rz51_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 j i * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hdgs2 a j i]
  try ring

include hdgs2 hgbe in
private lemma rz51 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i j c + dg c j i - dg j i c) * gb d e r * ig a d *
        ig b e * ig c r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hgbe i c j]
  conv_lhs => rw [h1]; simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination rz51_h1 ig f dg gb i j + rz51_h2 ig f dg gb hdgs2 i j - rz51_h1 ig f dg gb j i

private lemma rz54_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_5 (fun a b c d e => ?_)
  ring

include hdgs2 in
private lemma rz54_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 j i * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdgs2 a j i]
  try ring

include hdgs2 hgbe in
private lemma rz54 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  conv_lhs => simp only [hgbe, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination rz54_h1 ig f dg gbg i j + rz54_h2 ig f dg gbg hdgs2 i j - rz54_h1 ig f dg gbg j i

include higs hdgs2 hgbs in
private lemma rz55_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hdgs2 i b a, hgbs r e j, higs c a]
  try ring

include higs hdgs2 hgbs in
private lemma rz55_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hdgs2 a b i, hgbs r e j, higs c a]
  try ring

include higs hgbs in
private lemma rz55_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1,
    sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hgbs r e j, higs c b]
  try ring

include higs hdgs2 hgbs hgbe in
private lemma rz55 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d
        r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig a c *
        ig b e * ig d r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hgbe i c d]
  conv_lhs => rw [h1]; simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination rz55_h1 ig f dg gb higs hdgs2 hgbs i j + rz55_h2 ig f dg gb higs hdgs2 hgbs i j -
    rz55_h3 ig f dg gb higs hgbs i j

include higs hgbs in
private lemma rz58_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1,
    sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hgbs r e j, higs c a]
  try ring

include higs hdgs2 hgbs in
private lemma rz58_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  rw [sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hdgs2 a b i, hgbs r e j, higs c b]
  try ring

include higs hgbs in
private lemma rz58_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1,
    sum_swap_after_4]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hgbs r e j, higs c a]
  try ring

include higs hdgs2 hgbs hgbe in
private lemma rz58 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig a d *
        ig b e * ig c r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hgbe i c d]
  conv_lhs => rw [h1]; simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination rz58_h1 ig f dg gb higs hgbs i j + rz58_h2 ig f dg gb higs hdgs2 hgbs i j - rz58_h3
    ig f dg gb higs hgbs i j

private lemma rz59_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hgbe in
private lemma rz59 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e * ig c r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j i c + dg c i j - dg i j c) * gb d e r * ig a d *
        ig b e * ig c r) := by
    refine sum_congr_6 (fun a b c d e r => ?_)
    rw [hgbe j c i]
  conv_lhs => rw [h1]; simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination rz51_h1 ig f dg gb j i + rz59_h2 ig f dg gb i j - rz51_h1 ig f dg gb i j

private lemma rz60_h2 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 i j * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  rw [sum_swap_after_1, Finset.sum_comm]
  refine sum_congr_5 (fun a b c d e => ?_)
  ring

include hgbe in
private lemma rz60 (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  conv_lhs => simp only [hgbe, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linear_combination rz54_h1 ig f dg gbg j i + rz60_h2 ig f dg gbg i j - rz54_h1 ig f dg gbg i j

-- Keep the full jet data in the public interface for callers assembling all blocks.
include higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs
    hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe in
theorem lie_correction_zero_normal_form (i j : Fin n) :
    zeroOrderVectorCorrection ig cg f dig ga1 gbg dga1 dgbg i j
      + connectionDifferenceInsertion ig dig ga1 ga0 gbg dga1 dga0 f i j
      + connectionDifferenceQuadraticBlock ig cg ga1 ga0 f i j
      + (2 : ℝ) * (mixedConnectionHalfBlock ig cg ga1 ga0 gbg f i j + mixedConnectionHalfBlock ig cg ga1 ga0 gbg f j i)
      + curvatureContractionBlock ig ga0 dga0 f i j
    = zeroOrderCorrection ig cg f dg dig ga1 gbg gb dga1 dgbg dgb i j
      - (t2F ig ga0 dga0 f f3 i j - tpfF ig ga0 f3 i j)
      - firstDerivativeRemainder ig cg f ga0 ga1 gbg i j := by
  rw [connectionDifferenceInsertion_decomposition (ig := ig) (dg := dg) (gb := gb) (dig := dig) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (dga1 := dga1) (dga0 := dga0) (f := f) hgbe hdgs2 hga1e hga0s i j]
  rw [connectionDifferenceQuadraticBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (f := f) hcol
    higs hcgs hgbe hdgs2 hga1e hga0s i j]
  rw [mixedBackgroundHalfBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (f := f) hcol higs hcgs hgbe hdgs2 hga1e hga0s hgbgs i j]
  rw [mixedBackgroundHalfBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (f := f) hcol higs hcgs hgbe hdgs2 hga1e hga0s hgbgs j i]
  linear_combination
    (zero_order_vector_correction_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j) +
    (metric_derivative_block_normal_form ig f dig ga0 ga1 dga0 dga1 hfs i j) +
    (connection_square_block_normal_form ig f ga0 ga1 hfs i j) +
    (2 : ℝ) * (mixed_background_connection_block_normal_form ig cg f ga0 ga1 gbg higs hcgs hga1s hgbgs i
      j) +
    (2 : ℝ) * (mixed_background_connection_block_normal_form_swap ig cg f ga0 ga1 gbg higs hcgs hga1s
      hgbgs i j) +
    (background_deTurck_connection_block_normal_form ig f ga0 ga1 gbg hfs hga0s hga1s i j) +
    (curvature_contraction_block_normal_form (ig := ig) (ga0 := ga0) (dga0 := dga0) (f := f) higs hga0s
      hdga0s i j) -
    (zero_order_correction_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j) +
    (nf_t2h (ig := ig) (ga0 := ga0) (dga0 := dga0) (f := f) (f3 := f3) higs hga0s hdga0s hfs i j) +
    (first_derivative_remainder_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j) +
    (1 / 2 : ℝ) * (rz1 ig cg f dg dig gb hcgs hcol hdige i j) +
    (2 : ℝ) * (rz2 ig cg f dig ga1 gb hcgs hcol hga1e i j) -
    (2 : ℝ) * (rz3 ig cg f dg dig gbg higs hdige i j) -
    (rz4 ig cg f ga1 gb hcgs hcol hga1e i j) +
    (rz5 ig cg f ga1 gbg gb hcgs hcol hga1e i j) +
    (2 : ℝ) * (rz6 ig cg f ga1 gb higs hfs hga1e i j) -
    (2 : ℝ) * (rz7 ig cg f ga1 gbg gb hga1e i j) +
    (2 : ℝ) * (rz8 ig cg f ga1 gb hfs hga1s hga1e i j) -
    (2 : ℝ) * (rz9 ig cg f ga1 gbg gb higs hgbgs hga1e i j) +
    (rz10 ig cg f ga1 gb higs hcgs hfs hcol hga1e i j) +
    (rz11 ig cg f ga1 gb higs hcgs hfs hcol hga1e i j) -
    (rz12 ig cg f dg gbg gb higs hdgs2 hgbgs hgbe i j) -
    (rz13 ig cg f dg gbg gb higs hdgs2 hgbgs hgbe i j) +
    (1 / 2 : ℝ) * (rz1 ig cg f dg dig gb hcgs hcol hdige j i) +
    (2 : ℝ) * (rz2 ig cg f dig ga1 gb hcgs hcol hga1e j i) -
    (2 : ℝ) * (rz3 ig cg f dg dig gbg higs hdige j i) -
    (rz4 ig cg f ga1 gb hcgs hcol hga1e j i) +
    (rz5 ig cg f ga1 gbg gb hcgs hcol hga1e j i) +
    (2 : ℝ) * (rz6 ig cg f ga1 gb higs hfs hga1e j i) -
    (2 : ℝ) * (rz7 ig cg f ga1 gbg gb hga1e j i) +
    (2 : ℝ) * (rz8 ig cg f ga1 gb hfs hga1s hga1e j i) -
    (2 : ℝ) * (rz9 ig cg f ga1 gbg gb higs hgbgs hga1e j i) +
    (rz10 ig cg f ga1 gb higs hcgs hfs hcol hga1e j i) +
    (rz11 ig cg f ga1 gb higs hcgs hfs hcol hga1e j i) -
    (rz12 ig cg f dg gbg gb higs hdgs2 hgbgs hgbe j i) -
    (rz13 ig cg f dg gbg gb higs hdgs2 hgbgs hgbe j i) +
    (rz29 ig f dg ga1 gb hga1e i j) -
    (rz32 ig f dig gb dga1 dgb higs hdga1e i j) -
    (rz32 ig f dig gb dga1 dgb higs hdga1e j i) +
    (rz34 ig f dg dig ga0 higs hdige i j) -
    (rz35 ig f dig ga1 gb hga1e i j) +
    (rz36 ig f dg dig gb higs hdige i j) +
    (rz34 ig f dg dig ga0 higs hdige j i) -
    (rz35 ig f dig ga1 gb hga1e j i) +
    (rz36 ig f dg dig gb higs hdige j i) +
    (2 : ℝ) * (rz42 ig f ga0 ga1 gb hga0s hga1e i j) +
    (rz43 ig f dg ga0 gb higs hdgs2 hga0s hgbe i j) +
    (2 : ℝ) * (rz42 ig f ga0 ga1 gb hga0s hga1e j i) +
    (rz43 ig f dg ga0 gb higs hdgs2 hga0s hgbe j i) +
    (2 : ℝ) * (rz46 ig f ga1 gb hfs hga1e i j) +
    (rz47 ig f ga1 gb hfs hga1e i j) -
    (1 / 2 : ℝ) * (rz48 ig f ga1 gb hga1e i j) -
    (1 / 2 : ℝ) * (rz48 ig f ga1 gb hga1e j i) +
    (1 / 2 : ℝ) * (rz50 ig f dg gb higs hdgs2 hgbe i j) -
    (1 / 4 : ℝ) * (rz51 ig f dg gb hdgs2 hgbe i j) +
    (1 / 2 : ℝ) * (rz54 ig f dg gbg gb hdgs2 hgbe i j) +
    (1 / 2 : ℝ) * (rz55 ig f dg gb higs hdgs2 hgbs hgbe i j) +
    (1 / 2 : ℝ) * (rz58 ig f dg gb higs hdgs2 hgbs hgbe i j) -
    (1 / 4 : ℝ) * (rz59 ig f dg gb hgbe i j) +
    (1 / 2 : ℝ) * (rz60 ig f dg gbg gb hgbe i j) +
    (1 / 2 : ℝ) * (rz55 ig f dg gb higs hdgs2 hgbs hgbe j i) +
    (1 / 2 : ℝ) * (rz58 ig f dg gb higs hdgs2 hgbs hgbe j i)

end

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm
