/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Residue

/-!
# Shifting a horizontal segment in either direction

The contour may contain removable singularities on its edges. Integrating
the normalized representative shows that only the listed interior residues
matter. The sign is determined solely by the order of the two heights.
-/

open Complex Real Set Filter MeasureTheory Topology

variable {f : ℂ → ℂ} {a b c d : ℝ}

private lemma HIntegral_sub_of_le (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d → MeromorphicAt f z)
    (S : Finset ℂ) (hint : ∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (hreg : ∀ p : ℂ, p.re ∈ Icc a b → p.im ∈ Icc c d → p ∉ S → 0 ≤ meromorphicOrderAt f p) :
    HIntegral f a b c - HIntegral f a b d + VIntegral f b c d - VIntegral f a c d =
      (2 * π * I) * ∑ p ∈ S, residue f p := by
  let z : ℂ := a + c * I
  let w : ℂ := b + d * I
  have h₁ : z.re ≤ w.re := by simpa [z, w] using hab
  have h₂ : z.im ≤ w.im := by simpa [z, w] using hcd
  have hmem {p : ℂ} : p ∈ Rectangle z w ↔ p.re ∈ Icc a b ∧ p.im ∈ Icc c d := by
    rw [mem_Rect h₁ h₂]
    simp [z, w, and_assoc]
  have hm : MeromorphicOn f (Rectangle z w) :=
    fun p hp ↦ hf p (hmem.mp hp).1 (hmem.mp hp).2
  have hi : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p := by
    intro p hp
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le h₁, uIoo_of_le h₂]
    simpa [z, w] using hint p hp
  rw [← rectangleIntegral'_eq_sum_of_order_nonneg_off_finset h₁ h₂ hm S hi
    (fun p hp ↦ hreg p (hmem.mp hp).1 (hmem.mp hp).2), RectangleIntegral', smul_eq_mul,
    ← mul_assoc, mul_one_div_cancel (by simp [Real.pi_ne_zero]), one_mul]
  simp [RectangleIntegral, z, w]

theorem HIntegral_shift (hab : a ≤ b)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ uIcc c d → MeromorphicAt f z)
    (S : Finset ℂ) (hint : ∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ uIoo c d)
    (hreg : ∀ p : ℂ, p.re ∈ Icc a b → p.im ∈ uIcc c d → p ∉ S → 0 ≤ meromorphicOrderAt f p) :
    HIntegral f a b c = HIntegral f a b d + VIntegral f a c d - VIntegral f b c d +
      (if c ≤ d then 2 * π * I else -(2 * π * I)) * ∑ p ∈ S, residue f p := by
  split
  next h =>
    rw [uIcc_of_le h] at hf hreg
    rw [uIoo_of_le h] at hint
    rw [← HIntegral_sub_of_le hab h hf S hint hreg]
    abel
  next h =>
    have h' := le_of_not_ge h
    rw [uIcc_of_ge h'] at hf hreg
    rw [uIoo_of_ge h'] at hint
    rw [neg_mul, ← HIntegral_sub_of_le hab h' hf S hint hreg, VIntegral_symm (y₁ := d) (x := b),
      VIntegral_symm (y₁ := d) (x := a)]
    abel

/-- Removable boundary values do not contribute to the shift. -/
theorem HIntegral_shift_regular (hab : a ≤ b)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ uIcc c d → MeromorphicAt f z)
    (hreg : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ uIcc c d → 0 ≤ meromorphicOrderAt f z) :
    HIntegral f a b c = HIntegral f a b d + VIntegral f a c d - VIntegral f b c d := by
  simpa only [Finset.sum_empty, mul_zero, add_zero] using
    HIntegral_shift hab hf ∅ (by simp) fun p hp hq _ ↦ hreg p hp hq
