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

include higs in
private lemma nf_O0_h1 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b1 b4 * f b4 b3 * ig b3 b2 * ga1 b1 b2 b0 * dg b0 i j) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ga1 d e a * ig b d * ig c e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [higs d b]
  try ring

private lemma nf_O0_h3 (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b5, ∑ b6, ∑ b7, ig b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * f b7 b6 * ig b6 b5 * gb b1 b2 b5)) * dg b0 i j) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r *
        ig d e) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4,
    sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hfs in
private lemma nf_O0_h4 (i j : Fin n) :
    (∑ b8, ∑ b9, ∑ b10, f b8 j * (dig i b9 b10 * ga1 b9 b10 b8)) =
      (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

include hfs in
private lemma nf_O0_h6 (i j : Fin n) :
    (∑ b8, ∑ b9, ∑ b10, f b8 j * (ig b9 b10 * dga1 i b9 b10 b8)) =
      (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

include hfs in
private lemma nf_O0_h7 (i j : Fin n) :
    (∑ b8, ∑ b9, ∑ b10, f b8 j * (ig b9 b10 * dgbg i b9 b10 b8)) =
      (∑ a, ∑ b, ∑ c, dgbg i a b c * f j c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  rw [hfs c j]
  try ring

private lemma nf_O0_h8 (i j : Fin n) :
    (∑ b11, ∑ b12, ∑ b13, f i b11 * (dig j b12 b13 * ga1 b12 b13 b11)) =
      (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

private lemma nf_O0_h10 (i j : Fin n) :
    (∑ b11, ∑ b12, ∑ b13, f i b11 * (ig b12 b13 * dga1 j b12 b13 b11)) =
      (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

private lemma nf_O0_h11 (i j : Fin n) :
    (∑ b11, ∑ b12, ∑ b13, f i b11 * (ig b12 b13 * dgbg j b12 b13 b11)) =
      (∑ a, ∑ b, ∑ c, dgbg j a b c * f i c * ig a b) := by
  rw [Finset.sum_comm, sum_swap_after_1]
  refine sum_congr_3 (fun a b c => ?_)
  ring

include hcgs hdigs in
private lemma nf_O0_h12 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b17, ∑ b18, cg b14 j *
      (dig i b15 b18 * f b18 b17 * ig b17 b16 * ga1 b15 b16 b14)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * ga1 c e a * ig d e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hcgs a j, hdigs i c b]
  try ring

include higs hcgs hfs hga1s in
private lemma nf_O0_h13 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b17, ∑ b18, cg b14 j *
      (ig b15 b18 * f b18 b17 * dig i b17 b16 * ga1 b15 b16 b14)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * ga1 c e a * ig d e) := by
  rw [sum_swap_after_2, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hcgs a j, higs e d, hfs d b, hga1s e c a]
  try ring

include higs hcgs in
private lemma nf_O0_h16 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b19, ∑ b20, cg b14 j *
      (ig b15 b20 * f b20 b19 * ig b19 b16 * dga1 i b15 b16 b14)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dga1 i b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hcgs a j, higs e c]
  try ring

include higs hcgs in
private lemma nf_O0_h17 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b19, ∑ b20, cg b14 j *
      (ig b15 b20 * f b20 b19 * ig b19 b16 * dgbg i b15 b16 b14)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dgbg i b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hcgs a j, higs e c]
  try ring

private lemma nf_O0_h18' (i j : Fin n) :
    (∑ b15, ∑ b16, ∑ b21, ∑ b22, (1 / 2 : ℝ) * dig i b15 b16 * f j b22 * ig b22 b21 * gb b15 b16
      b21) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_2]
  refine sum_congr_4 (fun a b c d => ?_)
  ring

include hcol in
private lemma nf_O0_h18 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b21, ∑ b22, ∑ b23, cg b14 j *
      (dig i b15 b16 * ((1 / 2 : ℝ) * (ig b14 b23 * f b23 b22 * ig b22 b21 * gb b15 b16 b21)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d) := by
  have hstep : (∑ b14, ∑ b15, ∑ b16, ∑ b21, ∑ b22, ∑ b23, cg b14 j *
    (dig i b15 b16 * ((1 / 2 : ℝ) * (ig b14 b23 * f b23 b22 * ig b22 b21 * gb b15 b16 b21)))) =
      (∑ b15, ∑ b16, ∑ b21, ∑ b22, (1 / 2 : ℝ) * dig i b15 b16 * f j b22 * ig b22 b21 * gb b15 b16
        b21) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b15 b16 b21 b22 => ?_)
    rw [show (∑ b23, ∑ b14, cg b14 j *
      (dig i b15 b16 * ((1 / 2 : ℝ) * (ig b14 b23 * f b23 b22 * ig b22 b21 * gb b15 b16 b21)))) =
      (∑ b23, ∑ b14, cg b14 j * ig b14 b23 *
      ((1 / 2 : ℝ) * dig i b15 b16 * f b23 b22 * ig b22 b21 * gb b15 b16 b21)) from Finset.sum_congr
      rfl (fun b23 _ => Finset.sum_congr rfl (fun b14 _ => by ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b23 => (1 / 2 : ℝ) * dig i b15 b16 * f b23 b22 * ig b22 b21 * gb b15 b16 b21) j
  rw [hstep]
  exact nf_O0_h18' ig f dig gb i j

include hcgs in
private lemma nf_O0_h19 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b24, ∑ b25, ∑ b26, cg b14 j *
      (ig b15 b16 * ((1 / 2 : ℝ) * (dig i b14 b26 * f b26 b25 * ig b25 b24 * gb b15 b16 b24)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * dig i a b * f b c * gb d e r * ig c r *
        ig d e) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4,
    sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_6 (fun a b c d e r => ?_)
  rw [hcgs a j]
  try ring

private lemma nf_O0_h20' (i j : Fin n) :
    (∑ b15, ∑ b16, ∑ b24, ∑ b25, (1 / 2 : ℝ) * ig b15 b16 * f j b25 * dig i b25 b24 * gb b15 b16
      b24) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_2, sum_swap_after_1, Finset.sum_comm, sum_swap_after_2, sum_swap_after_1]
  refine sum_congr_4 (fun a b c d => ?_)
  ring

include hcol in
private lemma nf_O0_h20 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b24, ∑ b25, ∑ b26, cg b14 j *
      (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b26 * f b26 b25 * dig i b25 b24 * gb b15 b16 b24)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d) := by
  have hstep : (∑ b14, ∑ b15, ∑ b16, ∑ b24, ∑ b25, ∑ b26, cg b14 j *
    (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b26 * f b26 b25 * dig i b25 b24 * gb b15 b16 b24)))) =
      (∑ b15, ∑ b16, ∑ b24, ∑ b25, (1 / 2 : ℝ) * ig b15 b16 * f j b25 * dig i b25 b24 * gb b15 b16
        b24) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b15 b16 b24 b25 => ?_)
    rw [show (∑ b26, ∑ b14, cg b14 j *
      (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b26 * f b26 b25 * dig i b25 b24 * gb b15 b16 b24)))) =
      (∑ b26, ∑ b14, cg b14 j * ig b14 b26 *
      ((1 / 2 : ℝ) * ig b15 b16 * f b26 b25 * dig i b25 b24 * gb b15 b16 b24)) from Finset.sum_congr
      rfl (fun b26 _ => Finset.sum_congr rfl (fun b14 _ => by ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b26 => (1 / 2 : ℝ) * ig b15 b16 * f b26 b25 * dig i b25 b24 * gb b15 b16 b24) j
  rw [hstep]
  exact nf_O0_h20' ig f dig gb i j

include higs in
private lemma nf_O0_h21' (i j : Fin n) :
    (∑ b15, ∑ b16, ∑ b24, ∑ b27, (1 / 2 : ℝ) * ig b15 b16 * f j b27 * ig b27 b24 * dgb i b15 b16
      b24) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d) := by
  simp only [Finset.mul_sum]
  refine sum_congr_4 (fun a b c d => ?_)
  rw [higs d c]
  try ring

include higs hcol in
private lemma nf_O0_h21 (i j : Fin n) :
    (∑ b14, ∑ b15, ∑ b16, ∑ b24, ∑ b27, ∑ b28, cg b14 j *
      (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b28 * f b28 b27 * ig b27 b24 * dgb i b15 b16 b24)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d) := by
  have hstep : (∑ b14, ∑ b15, ∑ b16, ∑ b24, ∑ b27, ∑ b28, cg b14 j *
    (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b28 * f b28 b27 * ig b27 b24 * dgb i b15 b16 b24)))) =
      (∑ b15, ∑ b16, ∑ b24, ∑ b27, (1 / 2 : ℝ) * ig b15 b16 * f j b27 * ig b27 b24 * dgb i b15 b16
        b24) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b15 b16 b24 b27 => ?_)
    rw [show (∑ b28, ∑ b14, cg b14 j *
      (ig b15 b16 * ((1 / 2 : ℝ) * (ig b14 b28 * f b28 b27 * ig b27 b24 * dgb i b15 b16 b24)))) =
      (∑ b28, ∑ b14, cg b14 j * ig b14 b28 *
      ((1 / 2 : ℝ) * ig b15 b16 * f b28 b27 * ig b27 b24 * dgb i b15 b16 b24)) from Finset.sum_congr
      rfl (fun b28 _ => Finset.sum_congr rfl (fun b14 _ => by ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b28 => (1 / 2 : ℝ) * ig b15 b16 * f b28 b27 * ig b27 b24 * dgb i b15 b16 b24) j
  rw [hstep]
  exact nf_O0_h21' ig f dgb higs i j

include hdigs in
private lemma nf_O0_h22 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b32, ∑ b33, cg i b29 *
      (dig j b30 b33 * f b33 b32 * ig b32 b31 * ga1 b30 b31 b29)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e) := by
  rw [sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [hdigs j c b]
  try ring

include higs hfs hga1s in
private lemma nf_O0_h23 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b32, ∑ b33, cg i b29 *
      (ig b30 b33 * f b33 b32 * dig j b32 b31 * ga1 b30 b31 b29)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e) := by
  rw [sum_swap_after_2, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [higs e d, hfs d b, hga1s e c a]
  try ring

include higs in
private lemma nf_O0_h26 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b34, ∑ b35, cg i b29 *
      (ig b30 b35 * f b35 b34 * ig b34 b31 * dga1 j b30 b31 b29)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dga1 j b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [higs e c]
  try ring

include higs in
private lemma nf_O0_h27 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b34, ∑ b35, cg i b29 *
      (ig b30 b35 * f b35 b34 * ig b34 b31 * dgbg j b30 b31 b29)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dgbg j b c a * f d e * ig b d * ig c e) := by
  rw [sum_swap_after_3]
  refine sum_congr_5 (fun a b c d e => ?_)
  rw [higs e c]
  try ring

include hcgs hcol in
private lemma nf_O0_h28 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b36, ∑ b37, ∑ b38, cg i b29 *
      (dig j b30 b31 * ((1 / 2 : ℝ) * (ig b29 b38 * f b38 b37 * ig b37 b36 * gb b30 b31 b36)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i c * gb a b d * ig c d) := by
  have hstep : (∑ b29, ∑ b30, ∑ b31, ∑ b36, ∑ b37, ∑ b38, cg i b29 *
    (dig j b30 b31 * ((1 / 2 : ℝ) * (ig b29 b38 * f b38 b37 * ig b37 b36 * gb b30 b31 b36)))) =
      (∑ b30, ∑ b31, ∑ b36, ∑ b37, (1 / 2 : ℝ) * dig j b30 b31 * f i b37 * ig b37 b36 * gb b30 b31
        b36) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b30 b31 b36 b37 => ?_)
    rw [show (∑ b38, ∑ b29, cg i b29 *
      (dig j b30 b31 * ((1 / 2 : ℝ) * (ig b29 b38 * f b38 b37 * ig b37 b36 * gb b30 b31 b36)))) =
      (∑ b38, ∑ b29, cg b29 i * ig b29 b38 *
      ((1 / 2 : ℝ) * dig j b30 b31 * f b38 b37 * ig b37 b36 * gb b30 b31 b36)) from Finset.sum_congr
      rfl (fun b38 _ => Finset.sum_congr rfl (fun b29 _ => by rw [hcgs i b29]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b38 => (1 / 2 : ℝ) * dig j b30 b31 * f b38 b37 * ig b37 b36 * gb b30 b31 b36) i
  rw [hstep]
  exact nf_O0_h18' ig f dig gb j i

private lemma nf_O0_h29 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b39, ∑ b40, ∑ b41, cg i b29 *
      (ig b30 b31 * ((1 / 2 : ℝ) * (dig j b29 b41 * f b41 b40 * ig b40 b39 * gb b30 b31 b39)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * dig j a b * f b c * gb d e r * ig c r *
        ig d e) := by
  simp only [Finset.mul_sum]
  rw [sum_swap_after_4, sum_swap_after_3, sum_swap_after_2, sum_swap_after_1, sum_swap_after_4,
    sum_swap_after_3, sum_swap_after_2]
  refine sum_congr_6 (fun a b c d e r => ?_)
  ring

include hcgs hcol in
private lemma nf_O0_h30 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b39, ∑ b40, ∑ b41, cg i b29 *
      (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b41 * f b41 b40 * dig j b40 b39 * gb b30 b31 b39)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i a * gb c d b * ig c d) := by
  have hstep : (∑ b29, ∑ b30, ∑ b31, ∑ b39, ∑ b40, ∑ b41, cg i b29 *
    (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b41 * f b41 b40 * dig j b40 b39 * gb b30 b31 b39)))) =
      (∑ b30, ∑ b31, ∑ b39, ∑ b40, (1 / 2 : ℝ) * ig b30 b31 * f i b40 * dig j b40 b39 * gb b30 b31
        b39) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b30 b31 b39 b40 => ?_)
    rw [show (∑ b41, ∑ b29, cg i b29 *
      (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b41 * f b41 b40 * dig j b40 b39 * gb b30 b31 b39)))) =
      (∑ b41, ∑ b29, cg b29 i * ig b29 b41 *
      ((1 / 2 : ℝ) * ig b30 b31 * f b41 b40 * dig j b40 b39 * gb b30 b31 b39)) from Finset.sum_congr
      rfl (fun b41 _ => Finset.sum_congr rfl (fun b29 _ => by rw [hcgs i b29]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b41 => (1 / 2 : ℝ) * ig b30 b31 * f b41 b40 * dig j b40 b39 * gb b30 b31 b39) i
  rw [hstep]
  exact nf_O0_h20' ig f dig gb j i

include higs hcgs hcol in
private lemma nf_O0_h31 (i j : Fin n) :
    (∑ b29, ∑ b30, ∑ b31, ∑ b39, ∑ b42, ∑ b43, cg i b29 *
      (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b43 * f b43 b42 * ig b42 b39 * dgb j b30 b31 b39)))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb j a b c * f i d * ig a b * ig c d) := by
  have hstep : (∑ b29, ∑ b30, ∑ b31, ∑ b39, ∑ b42, ∑ b43, cg i b29 *
    (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b43 * f b43 b42 * ig b42 b39 * dgb j b30 b31 b39)))) =
      (∑ b30, ∑ b31, ∑ b39, ∑ b42, (1 / 2 : ℝ) * ig b30 b31 * f i b42 * ig b42 b39 * dgb j b30 b31
        b39) := by
    rw [Finset.sum_comm, sum_swap_after_1, sum_swap_after_2, sum_swap_after_3, sum_swap_after_4]
    refine sum_congr_4 (fun b30 b31 b39 b42 => ?_)
    rw [show (∑ b43, ∑ b29, cg i b29 *
      (ig b30 b31 * ((1 / 2 : ℝ) * (ig b29 b43 * f b43 b42 * ig b42 b39 * dgb j b30 b31 b39)))) =
      (∑ b43, ∑ b29, cg b29 i * ig b29 b43 *
      ((1 / 2 : ℝ) * ig b30 b31 * f b43 b42 * ig b42 b39 * dgb j b30 b31 b39)) from Finset.sum_congr
      rfl (fun b43 _ => Finset.sum_congr rfl (fun b29 _ => by rw [hcgs i b29]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b43 => (1 / 2 : ℝ) * ig b30 b31 * f b43 b42 * ig b42 b39 * dgb j b30 b31 b39) i
  rw [hstep]
  exact nf_O0_h21' ig f dgb higs j i

-- Keep the full jet data in the public interface for callers assembling all blocks.
include higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs
    hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe in
theorem zero_order_correction_normal_form (i j : Fin n) :
    zeroOrderCorrection ig cg f dg dig ga1 gbg gb dga1 dgbg dgb i j =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dga1 j b c a * f d e * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dgbg j b c a * f d e * ig b d * ig c e)
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * dig j a b * f b c * gb d e r * ig c
        r * ig d e))
      + ((-2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * gbg c e a * ig d e))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dga1 i b c a * f d e * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dgbg i b c a * f d e * ig b d * ig c e)
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * dig i a b * f b c * gb d e r * ig c
        r * ig d e))
      + ((-2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * ga1 c e a * ig d e))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * gbg c e a * ig d e))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ga1 d e a * ig b d * ig c e))
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r
        * ig d e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b)
      + (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b)
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d))
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb j a b c * f i d * ig a b * ig c d))
      + (-(∑ a, ∑ b, ∑ c, dgbg i a b c * f j c * ig a b))
      + (-(∑ a, ∑ b, ∑ c, dgbg j a b c * f i c * ig a b))
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d))
      + (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c)
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d))
      + (-(∑ a, ∑ b, ∑ c, dig i a b * f j c * gbg a b c))
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i a * gb c d b * ig c d))
      + (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c)
      + ((-1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i c * gb a b d * ig c d))
      + (-(∑ a, ∑ b, ∑ c, dig j a b * f i c * gbg a b c)) := by
  conv_lhs =>
    simp only [zeroOrderCorrection, deTurckVectorCorrection, zeroOrderDerivativeCorrection,
      deTurckVectorFieldDerivative, christoffelCorrection]
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linear_combination
    - nf_O0_h1 ig f dg ga1 higs i j +
    nf_O0_h1 ig f dg gbg higs i j -
    nf_O0_h3 ig f dg gb i j +
    nf_O0_h4 f dig ga1 hfs i j -
    nf_O0_h4 f dig gbg hfs i j +
    nf_O0_h6 ig f dga1 hfs i j -
    nf_O0_h7 ig f dgbg hfs i j +
    nf_O0_h8 f dig ga1 i j -
    nf_O0_h8 f dig gbg i j +
    nf_O0_h10 ig f dga1 i j -
    nf_O0_h11 ig f dgbg i j -
    nf_O0_h12 ig cg f dig ga1 hcgs hdigs i j -
    nf_O0_h13 ig cg f dig ga1 higs hcgs hfs hga1s i j +
    nf_O0_h12 ig cg f dig gbg hcgs hdigs i j +
    nf_O0_h13 ig cg f dig gbg higs hcgs hfs hgbgs i j -
    nf_O0_h16 ig cg f dga1 higs hcgs i j +
    nf_O0_h17 ig cg f dgbg higs hcgs i j -
    nf_O0_h18 ig cg f dig gb hcol i j -
    nf_O0_h19 ig cg f dig gb hcgs i j -
    nf_O0_h20 ig cg f dig gb hcol i j -
    nf_O0_h21 ig cg f dgb higs hcol i j -
    nf_O0_h22 ig cg f dig ga1 hdigs i j -
    nf_O0_h23 ig cg f dig ga1 higs hfs hga1s i j +
    nf_O0_h22 ig cg f dig gbg hdigs i j +
    nf_O0_h23 ig cg f dig gbg higs hfs hgbgs i j -
    nf_O0_h26 ig cg f dga1 higs i j +
    nf_O0_h27 ig cg f dgbg higs i j -
    nf_O0_h28 ig cg f dig gb hcgs hcol i j -
    nf_O0_h29 ig cg f dig gb i j -
    nf_O0_h30 ig cg f dig gb hcgs hcol i j -
    nf_O0_h31 ig cg f dgb higs hcgs hcol i j

end

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm
