/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Entropy
public import Mathlib.Probability.Distributions.Uniform
import ReasLib.Probability.CrossEntropy
import ReasLib.InformationTheory.Entropy

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Shannon entropy on finite alphabets

The Shannon entropy of a finite probability mass function is at most the
logarithm of the alphabet size, with equality for the uniform law.
Pushing a law forward along a function cannot increase its entropy, and
injective maps preserve it.

For an optional value, the entropy is bounded by the binary entropy of
presence plus the probability of presence times the logarithm of the
number of possible present values.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open scoped BigOperators

universe u

variable {E : Type u} [Fintype E]

/-- On a finite alphabet, natural-log cross-entropy against the uniform PMF equals
the logarithm of the cardinality. -/
private theorem crossEntropy_uniformOfFintype_eq_log_card [hE : Nonempty E] (p : PMF E) :
    PMF.crossEntropyInBase
        ⟨Real.exp 1, Real.exp_pos 1, ne_of_gt (Real.one_lt_exp_iff.2 zero_lt_one)⟩
        p (PMF.uniformOnFintype E) =
      (Real.log (Fintype.card E) : EReal) := by
  have huniform_ne_zero : ∀ e : E, PMF.uniformOnFintype E e ≠ 0 := by
    intro e
    simp [PMF.uniformOnFintype_apply]
  let g : E → ℝ := fun e ↦ (p e).toReal * Real.log ((PMF.uniformOnFintype E e).toReal)
  have hterm : ∀ e : E,
      ((p e : EReal) * ENNReal.log (PMF.uniformOnFintype E e)) =
        ((g e : ℝ) : EReal) := by
    intro e
    -- Convert the strictly positive uniform mass to an ordinary real logarithm.
    rw [ENNReal.log_pos_real (huniform_ne_zero e) ((PMF.uniformOnFintype E).apply_ne_top e)]
    rw [← EReal.coe_ennreal_toReal (p.apply_ne_top e), ← EReal.coe_mul]
  calc
    PMF.crossEntropyInBase
        ⟨Real.exp 1, Real.exp_pos 1, ne_of_gt (Real.one_lt_exp_iff.2 zero_lt_one)⟩
        p (PMF.uniformOnFintype E) =
        -∑ e : E, ((p e : EReal) * ENNReal.log (PMF.uniformOnFintype E e)) := by
      -- For the natural logarithm base, the base-change factor is `1`.
      rw [PMF.crossEntropyInBase_def, tsum_fintype]
      simp
    _ = -∑ e : E, (((g e : ℝ) : EReal)) := by
      simp_rw [hterm]
    _ = ((-∑ e : E, g e : ℝ) : EReal) := by
      -- Move the finite real sum through the `EReal` coercion once and for all.
      have hsum (s : Finset E) :
          Finset.sum s (fun e ↦ ((g e : ℝ) : EReal)) =
            ((Finset.sum s g : ℝ) : EReal) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | @cons a s ha ih =>
            calc
              Finset.sum (Finset.cons a s ha) (fun e ↦ ((g e : ℝ) : EReal)) =
                ((g a : ℝ) : EReal) + Finset.sum s (fun e ↦ ((g e : ℝ) : EReal)) := by
                simp
              _ = ((g a : ℝ) : EReal) + ((Finset.sum s g : ℝ) : EReal) := by
                rw [ih]
              _ = (((g a + Finset.sum s g : ℝ)) : EReal) := by
                simp
              _ = ((Finset.sum (Finset.cons a s ha) g : ℝ) : EReal) := by
                simp
      simpa using congrArg Neg.neg (hsum Finset.univ)
    _ = ((-∑ e : E, (p e).toReal * Real.log ((Fintype.card E : ℝ)⁻¹) : ℝ) : EReal) := by
      simp [g, PMF.uniformOnFintype_apply, ENNReal.toReal_inv]
    _ = (Real.log (Fintype.card E) : EReal) := by
      -- The logarithm is constant across the finite sum, and the total mass is `1`.
      congr 1
      calc
        -∑ e : E, (p e).toReal * Real.log ((Fintype.card E : ℝ)⁻¹) =
            -((∑ e : E, (p e).toReal) * Real.log ((Fintype.card E : ℝ)⁻¹)) := by
          rw [Finset.sum_mul]
        _ = -(1 * Real.log ((Fintype.card E : ℝ)⁻¹)) := by
          rw [PMF.sum_toReal_eq_one p]
        _ = -Real.log ((Fintype.card E : ℝ)⁻¹) := by rw [one_mul]
        _ = Real.log (Fintype.card E) := by
          rw [Real.log_inv, neg_neg]

/-- The Shannon entropy of a PMF on a finite alphabet is at most the natural logarithm
of the cardinality of the alphabet. -/
theorem entropy_le_log_card (p : PMF E) :
    entropy p ≤ (Real.log (Fintype.card E) : EReal) := by
  obtain ⟨e, _⟩ := p.support_nonempty
  have hE : Nonempty E := ⟨e⟩
  let q := @PMF.uniformOnFintype E _ hE
  let b : LogBase := ⟨Real.exp 1, Real.exp_pos 1, ne_of_gt (Real.one_lt_exp_iff.2 zero_lt_one)⟩
  have hb : 1 < (b : ℝ) := Real.one_lt_exp_iff.2 zero_lt_one
  -- Compare to the uniform PMF, which has total mass one.
  calc
    entropy p = entropyInBase b p := entropy_eq_entropyInBase p
    _ ≤ PMF.crossEntropyInBase b p q :=
      PMF.entropyInBase_le_crossEntropyInBase b hb p q (le_of_eq q.tsum_coe)
    _ = (Real.log (Fintype.card E) : EReal) :=
      crossEntropy_uniformOfFintype_eq_log_card (hE := hE) p

/-- The uniform PMF on a finite nonempty alphabet has Shannon entropy equal to the natural
logarithm of its cardinality, since each atom has mass `(Fintype.card E)⁻¹`. -/
theorem entropy_uniformOfFintype_eq_log_card [Nonempty E] :
    entropy (PMF.uniformOnFintype E) = (Real.log (Fintype.card E) : EReal) := by
  have hcard : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [entropy_eq_sum]
  simp [PMF.uniformOnFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv,
    Real.log_inv, hcard]

namespace PMF

/-- An injective relabeling of a finite pmf preserves Shannon entropy.
-/
theorem entropy_map_eq_of_injective {α : Type*} {β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (hf : Function.Injective f) :
    entropy (PMF.map f p) = entropy p := by
  classical
  -- Local instance justification (proof-local temporary data): The finite entropy sum enumerates the source alphabet using its given finiteness.
  letI : Fintype α := Fintype.ofFinite α
  -- Local instance justification (proof-local temporary data): The finite entropy sum enumerates the target alphabet using its given finiteness.
  letI : Fintype β := Fintype.ofFinite β
  let φ : β → ℝ := fun b ↦ ((PMF.map f p) b).toReal * Real.log (((PMF.map f p) b).toReal)
  have hmap : ∀ a : α, PMF.map f p (f a) = p a := by
    intro a
    -- Proof comment: injectivity collapses the pushed-forward mass at `f a` to the single source
    -- atom `a`.
    rw [PMF.map_apply]
    refine (tsum_eq_single a ?_).trans ?_
    · intro a' ha'
      have hneq : f a ≠ f a' := fun h ↦ ha' ((hf h).symm)
      simp [hneq]
    · simp
  have hzero : ∀ b : β, b ∉ Set.range f → PMF.map f p b = 0 := by
    intro b hb
    -- Proof comment: target points outside the image receive no mass.
    rw [PMF.map_apply, ENNReal.tsum_eq_zero]
    intro a
    by_cases hba : b = f a
    · exact (hb ⟨a, hba.symm⟩).elim
    · simp [hba]
  have himage :
      Finset.univ.filter (fun b : β ↦ b ∈ Set.range f) = (Finset.univ.image f) := by
    -- Proof comment: on a finite target alphabet, filtering by the range gives the image set.
    ext b
    simp
  have hfilter_sum :
      Finset.univ.sum φ = (Finset.univ.filter (fun b : β ↦ b ∈ Set.range f)).sum φ := by
    -- Proof comment: points outside the image contribute zero to the entropy sum.
    have hsubset :
        Finset.univ.filter (fun b : β ↦ b ∈ Set.range f) ⊆ Finset.univ := by
      intro b hb
      simp
    have hvanish :
        ∀ b ∈ Finset.univ, b ∉ Finset.univ.filter (fun b : β ↦ b ∈ Set.range f) → φ b = 0 := by
      intro b hb hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hb0 : PMF.map f p b = 0 := hzero b hnot
      dsimp [φ]
      rw [hb0]
      norm_num
    simpa using (Finset.sum_subset hsubset hvanish).symm
  have hreindex :
      (Finset.univ.image f).sum φ = Finset.univ.sum (fun a : α ↦ φ (f a)) := by
    -- Proof comment: reindex the entropy sum along the injective relabeling.
    simpa using (Finset.sum_image (s := Finset.univ) (f := φ) hf.injOn)
  have hpointwise :
      Finset.univ.sum (fun a : α ↦ φ (f a)) =
        Finset.univ.sum (fun a : α ↦ (p a).toReal * Real.log ((p a).toReal)) := by
    -- Proof comment: on image points, the relabeled pmf agrees with the original pmf.
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [φ]
    rw [hmap a]
  rw [entropy_eq_sum, entropy_eq_sum]
  calc
    ((-(Finset.univ.sum φ) : ℝ) : EReal) =
        ((-((Finset.univ.filter (fun b : β ↦ b ∈ Set.range f)).sum φ) : ℝ) : EReal) := by
      simpa using congrArg (fun t : ℝ ↦ ((-t : ℝ) : EReal)) hfilter_sum
    _ = ((-((Finset.univ.image f).sum φ) : ℝ) : EReal) := by
      rw [himage]
    _ = ((-(Finset.univ.sum fun a : α ↦ φ (f a)) : ℝ) : EReal) := by
      simpa using congrArg (fun t : ℝ ↦ ((-t : ℝ) : EReal)) hreindex
    _ = ((-(Finset.univ.sum fun a : α ↦ (p a).toReal * Real.log ((p a).toReal)) : ℝ) : EReal) := by
      simpa using congrArg (fun t : ℝ ↦ ((-t : ℝ) : EReal)) hpointwise

/-- Merging two nonnegative masses cannot increase their Shannon contribution. -/
private theorem negMulLog_add_le
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  by_cases hxy : x + y = 0
  · -- Proof comment: if the total mass is zero, both summands already vanish.
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · -- Proof comment: otherwise normalize by the total mass and use the multiplicative formula for
    -- `Real.negMulLog`.
    set s : ℝ := x + y
    have hxy' : x + y ≠ 0 := by
      simpa [s] using hxy
    have hs : 0 < s := by
      dsimp [s]
      exact lt_of_le_of_ne (add_nonneg hx hy) (by simpa [ne_comm] using hxy')
    have hs_nonneg : 0 ≤ s := le_of_lt hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hxs : x = s * (x / s) := by
      field_simp [s, hs_ne]
    have hys : y = s * (y / s) := by
      field_simp [s, hs_ne]
    have hx_div_nonneg : 0 ≤ x / s := by positivity
    have hy_div_nonneg : 0 ≤ y / s := by positivity
    have hx_div_le_one : x / s ≤ 1 := by
      have hle : x ≤ s := by
        dsimp [s]
        linarith
      field_simp [hs_ne]
      linarith
    have hy_div_le_one : y / s ≤ 1 := by
      have hle : y ≤ s := by
        dsimp [s]
        linarith
      field_simp [hs_ne]
      linarith
    have hsum_div : x / s + y / s = 1 := by
      field_simp [s, hs_ne]
      ring
    have hsplit :
        Real.negMulLog s + (s * Real.negMulLog (x / s) + s * Real.negMulLog (y / s)) =
          ((x / s) * Real.negMulLog s + s * Real.negMulLog (x / s)) +
            ((y / s) * Real.negMulLog s + s * Real.negMulLog (y / s)) := by
      calc
        Real.negMulLog s + (s * Real.negMulLog (x / s) + s * Real.negMulLog (y / s)) =
            ((x / s + y / s) * Real.negMulLog s) +
              (s * Real.negMulLog (x / s) + s * Real.negMulLog (y / s)) := by
          rw [hsum_div]
          ring
        _ =
            ((x / s) * Real.negMulLog s + s * Real.negMulLog (x / s)) +
              ((y / s) * Real.negMulLog s + s * Real.negMulLog (y / s)) := by
          ring
    have hnegMulLog_x :
        Real.negMulLog x = (x / s) * Real.negMulLog s + s * Real.negMulLog (x / s) := by
      calc
        Real.negMulLog x = Real.negMulLog (s * (x / s)) := by
          exact congrArg Real.negMulLog hxs
        _ = (x / s) * Real.negMulLog s + s * Real.negMulLog (x / s) := by
          rw [Real.negMulLog_mul]
    have hnegMulLog_y :
        Real.negMulLog y = (y / s) * Real.negMulLog s + s * Real.negMulLog (y / s) := by
      calc
        Real.negMulLog y = Real.negMulLog (s * (y / s)) := by
          exact congrArg Real.negMulLog hys
        _ = (y / s) * Real.negMulLog s + s * Real.negMulLog (y / s) := by
          rw [Real.negMulLog_mul]
    calc
      Real.negMulLog (x + y) = Real.negMulLog s := by simp [s]
      _ ≤ Real.negMulLog s + (s * Real.negMulLog (x / s) + s * Real.negMulLog (y / s)) := by
        have hx_term_nonneg : 0 ≤ s * Real.negMulLog (x / s) := by
          exact mul_nonneg hs_nonneg (Real.negMulLog_nonneg hx_div_nonneg hx_div_le_one)
        have hy_term_nonneg : 0 ≤ s * Real.negMulLog (y / s) := by
          exact mul_nonneg hs_nonneg (Real.negMulLog_nonneg hy_div_nonneg hy_div_le_one)
        linarith
      _ =
          ((x / s) * Real.negMulLog s + s * Real.negMulLog (x / s)) +
            ((y / s) * Real.negMulLog s + s * Real.negMulLog (y / s)) := by
        exact hsplit
      _ = Real.negMulLog x + Real.negMulLog y := by
        rw [hnegMulLog_x, hnegMulLog_y]

/-- The Shannon contribution of a finite sum of nonnegative masses is
bounded by the sum of the individual contributions. -/
private theorem negMulLog_sum_le_sum_negMulLog
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.negMulLog (Finset.sum s w) ≤ Finset.sum s (fun i ↦ Real.negMulLog (w i)) := by
  induction s using Finset.cons_induction with
  | empty =>
      -- Proof comment: the empty sum has zero Shannon contribution.
      simp [Real.negMulLog_zero]
  | @cons a s ha ih =>
      -- Proof comment: split off one mass and apply the two-point superadditivity step.
      have hwa : 0 ≤ w a := hw a (by simp)
      have hws : ∀ i ∈ s, 0 ≤ w i := by
        intro i hi
        exact hw i (by simp [hi])
      have hsum_nonneg : 0 ≤ Finset.sum s w := Finset.sum_nonneg hws
      calc
        Real.negMulLog (Finset.sum (Finset.cons a s ha) w) =
            Real.negMulLog (w a + Finset.sum s w) := by
          simp
        _ ≤ Real.negMulLog (w a) + Real.negMulLog (Finset.sum s w) :=
          negMulLog_add_le hwa hsum_nonneg
        _ ≤ Real.negMulLog (w a) + Finset.sum s (fun i ↦ Real.negMulLog (w i)) := by
          gcongr
          exact ih hws
        _ = Finset.sum (Finset.cons a s ha) (fun i ↦ Real.negMulLog (w i)) := by
          simp

/-- Deterministic coding on a finite alphabet cannot increase Shannon
entropy. -/
theorem entropy_map_le
    {α β : Type*} [Finite α] [Finite β] (p : PMF α) (Φ : α → β) :
    entropy (PMF.map Φ p) ≤ entropy p := by
  classical
  -- Local instance justification (proof-local temporary data): The finite entropy sum enumerates the source alphabet using its given finiteness.
  letI : Fintype α := Fintype.ofFinite α
  -- Local instance justification (proof-local temporary data): The finite entropy sum enumerates the target alphabet using its given finiteness.
  letI : Fintype β := Fintype.ofFinite β
  have hmap_apply (b : β) :
      ((PMF.map Φ p) b).toReal =
        Finset.sum (Finset.univ.filter (fun a : α ↦ Φ a = b)) fun a ↦ (p a).toReal := by
    calc
      ((PMF.map Φ p) b).toReal =
          (∑' a : α, if b = Φ a then p a else 0).toReal := by
        rw [PMF.map_apply]
      _ = (∑ a : α, if b = Φ a then p a else 0).toReal := by
        rw [tsum_fintype]
      _ = ∑ a : α, (if b = Φ a then p a else 0).toReal := by
        refine ENNReal.toReal_sum ?_
        intro a ha
        by_cases hab : b = Φ a
        · simp [hab, p.apply_ne_top a]
        · simp [hab]
      _ = Finset.sum (Finset.univ.filter (fun a : α ↦ Φ a = b)) fun a ↦ (p a).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro a ha
        by_cases hab : Φ a = b
        · simp [hab]
        · have hab' : b ≠ Φ a := by
            simpa [eq_comm] using hab
          simp [hab, hab']
  have hfiber :
      ∑ b : β, Real.negMulLog (((PMF.map Φ p) b).toReal) ≤
        ∑ b : β,
          Finset.sum (Finset.univ.filter (fun a : α ↦ Φ a = b))
            fun a ↦ Real.negMulLog ((p a).toReal) := by
    -- Proof comment: apply the finite superadditivity estimate fiberwise to each value of `Φ`.
    refine Finset.sum_le_sum ?_
    intro b hb
    rw [hmap_apply b]
    refine negMulLog_sum_le_sum_negMulLog _ _ ?_
    intro a ha
    exact ENNReal.toReal_nonneg
  have hfiberwise :
      (∑ b : β,
        Finset.sum (Finset.univ.filter (fun a : α ↦ Φ a = b))
          fun a ↦ Real.negMulLog ((p a).toReal)) =
        ∑ a : α, Real.negMulLog ((p a).toReal) := by
    -- Proof comment: the fiberwise decomposition reassembles into the original entropy sum.
    simpa using
      (Finset.sum_fiberwise (s := Finset.univ) (g := Φ)
        (f := fun a : α ↦ Real.negMulLog ((p a).toReal)))
  rw [entropy_eq_sum, entropy_eq_sum]
  apply EReal.coe_le_coe
  calc
    (-∑ b : β, ((PMF.map Φ p) b).toReal * Real.log (((PMF.map Φ p) b).toReal) : ℝ) =
        ∑ b : β, Real.negMulLog (((PMF.map Φ p) b).toReal) := by
      simp [Real.negMulLog_def]
    _ ≤ ∑ b : β,
          Finset.sum (Finset.univ.filter (fun a : α ↦ Φ a = b))
            fun a ↦ Real.negMulLog ((p a).toReal) := hfiber
    _ = ∑ a : α, Real.negMulLog ((p a).toReal) := hfiberwise
    _ = (-∑ a : α, (p a).toReal * Real.log ((p a).toReal) : ℝ) := by
      simp [Real.negMulLog_def]

/-- The Shannon entropy of a PMF on `Option β` is bounded by the binary entropy of
presence plus the probability of presence times the logarithm of the cardinality of `β`. -/
theorem entropy_option_le {β : Type*} [Fintype β] (p : PMF (Option β)) :
    entropy p ≤
      ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
          (1 - (p none).toReal) * Real.log (Fintype.card β)) : ℝ) := by
  classical
  have hnone_le_one : (p none).toReal ≤ 1 := by
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one none)
  have hsome_sum_real : ∑ b : β, (p (some b)).toReal = 1 - (p none).toReal := by
    have htotal :
        (p none).toReal + ∑ b : β, (p (some b)).toReal = 1 := by
      simpa [Fintype.sum_option, add_comm, add_left_comm, add_assoc] using PMF.sum_toReal_eq_one p
    linarith
  have hentropy_expand :
      entropy p =
        ((Real.negMulLog ((p none).toReal) +
            ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) := by
    -- Proof comment: split the finite entropy sum into the `none` atom and the `some` atoms.
    rw [entropy_eq_sum]
    congr 1
    simp [Fintype.sum_option, Real.negMulLog_def, add_comm, add_left_comm, add_assoc]
  by_cases hq : 1 - (p none).toReal = 0
  · have hpnone : (p none).toReal = 1 := by
      linarith
    have hsome_zero :
        ∀ b : β, (p (some b)).toReal = 0 := by
      intro b
      have hsum_zero : ∑ b : β, (p (some b)).toReal = 0 := by
        simpa [hq] using hsome_sum_real
      exact
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ ↦ ENNReal.toReal_nonneg)).mp hsum_zero b (by simp)
    calc
      entropy p =
          ((Real.negMulLog ((p none).toReal) +
              ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) :=
        hentropy_expand
      _ ≤
          ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
              (1 - (p none).toReal) * Real.log (Fintype.card β) : ℝ) : EReal) := by
        rw [hpnone]
        simp [hsome_zero]
  · set q : ℝ := 1 - (p none).toReal with hq_def
    have hq_pos : 0 < q := by
      have hq_nonneg' : 0 ≤ q := by
        dsimp [q]
        linarith
      exact lt_of_le_of_ne hq_nonneg' (by simpa [eq_comm] using hq)
    have hq_nonneg : 0 ≤ q := le_of_lt hq_pos
    let w : β → ENNReal := fun b ↦ ENNReal.ofReal ((p (some b)).toReal / q)
    have hw_sum_real : ∑ b : β, (p (some b)).toReal / q = 1 := by
      calc
        ∑ b : β, (p (some b)).toReal / q = (∑ b : β, (p (some b)).toReal) / q := by
          rw [Finset.sum_div]
        _ = q / q := by rw [hsome_sum_real, hq_def]
        _ = 1 := by
          field_simp [hq_pos.ne']
    have hw_sum : ∑ b : β, w b = 1 := by
      rw [show (∑ b : β, w b) =
          ENNReal.ofReal (∑ b : β, (p (some b)).toReal / q) by
        simpa [w] using
          (ENNReal.ofReal_sum_of_nonneg
            (s := Finset.univ)
            (f := fun b : β ↦ (p (some b)).toReal / q)
            (fun b _ ↦ by positivity)).symm]
      rw [hw_sum_real]
      simp
    let r : PMF β := PMF.ofFintype w hw_sum
    have hr_apply (b : β) : (r b).toReal = (p (some b)).toReal / q := by
      have hw_nonneg : 0 ≤ (p (some b)).toReal / q := by
        positivity
      simp [r, w, PMF.ofFintype_apply, hw_nonneg]
    have hsome_negMulLog :
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
          Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
      -- Proof comment: normalize the `some` masses by their total mass `q` and factor each
      -- Shannon contribution through `Real.negMulLog_mul`.
      calc
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
            ∑ b : β, Real.negMulLog (q * (r b).toReal) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          have hmul : q * (r b).toReal = (p (some b)).toReal := by
            rw [hr_apply b]
            field_simp [hq_pos.ne']
          rw [← hmul]
        _ =
            ∑ b : β,
              ((r b).toReal * Real.negMulLog q + q * Real.negMulLog ((r b).toReal)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          rw [Real.negMulLog_mul]
        _ =
            (∑ b : β, (r b).toReal) * Real.negMulLog q +
              q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        _ = Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) := by
          simp [PMF.sum_toReal_eq_one r]
    have hr_entropy :
        entropy r = ((∑ b : β, Real.negMulLog ((r b).toReal) : ℝ) : EReal) := by
      rw [entropy_eq_sum]
      simp [Real.negMulLog_def]
    have hr_bound :
        ∑ b : β, Real.negMulLog ((r b).toReal) ≤ Real.log (Fintype.card β) := by
      exact EReal.coe_le_coe_iff.mp <| by
        rw [← hr_entropy]
        exact entropy_le_log_card r
    have hsome_bound :
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) ≤
          Real.negMulLog q + q * Real.log (Fintype.card β) := by
      calc
        ∑ b : β, Real.negMulLog ((p (some b)).toReal) =
            Real.negMulLog q + q * ∑ b : β, Real.negMulLog ((r b).toReal) :=
          hsome_negMulLog
        _ ≤ Real.negMulLog q + q * Real.log (Fintype.card β) := by
          gcongr
    calc
      entropy p =
          ((Real.negMulLog ((p none).toReal) +
              ∑ b : β, Real.negMulLog ((p (some b)).toReal) : ℝ) : EReal) :=
        hentropy_expand
      _ ≤
          ((Real.negMulLog ((p none).toReal) + (Real.negMulLog q +
              q * Real.log (Fintype.card β)) : ℝ) : EReal) := by
        apply EReal.coe_le_coe
        linarith [hsome_bound]
      _ =
          ((Real.negMulLog ((p none).toReal) + Real.negMulLog (1 - (p none).toReal) +
              (1 - (p none).toReal) * Real.log (Fintype.card β) : ℝ) : EReal) := by
        simp [q, add_assoc]

end PMF
