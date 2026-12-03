/- Adapted from the periodic and tail-space jet evolutions in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.Calculus.Deriv.AffineExtension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Time regularity of a graded drift-diffusion equation -/

@[expose] public noncomputable section

open Set

namespace ReasLib

/-- Continuity on every finite time interval implies continuity on the nonnegative half-line. -/
theorem continuousOn_Ici_of_continuousOn_Icc {E : Type*} [TopologicalSpace E] {u : ℝ → E}
    (hu : ∀ T ≥ 0, ContinuousOn u (Icc 0 T)) : ContinuousOn u (Ici 0) := by
  intro t ht
  have hlt : t < t + 1 := lt_add_one t
  have hc := hu (t + 1) (ht.trans hlt.le) t ⟨ht, hlt.le⟩
  apply (continuousWithinAt_inter (Iio_mem_nhds hlt)).mp
  exact hc.mono fun _ hr => ⟨hr.1, hr.2.le⟩

/-- A curve and its prescribed derivative vanish up to time zero. A right derivative
on the nonnegative half-line therefore gives the derivative on the entire real line. -/
theorem hasDerivAt_of_zero_on_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u d : ℝ → E} (hu : ∀ t ≤ 0, u t = 0) (hd : ∀ t ≤ 0, d t = 0)
    (h : ∀ t ≥ 0, HasDerivWithinAt u (d t) (Ici 0) t) (t : ℝ) : HasDerivAt u (d t) t :=
  hasDerivAt_affineExtension (g := u) (x := 0) (v := 0)
    (fun r hr => by simpa using hu r hr) (fun _ _ => rfl) hd
    (by simpa only [hd 0 le_rfl] using h 0 le_rfl)
    (fun r hr => (h r hr.le).hasDerivAt (Ici_mem_nhds hr)) t

/-- Every level of a continuous jet hierarchy is smooth in time if its derivative
is the sum of a linear diffusion term, smooth forcing and a finite bilinear drift.
The induction is simultaneous in the jet level, so the loss of two levels in the
diffusion term does not cost time regularity. -/
theorem contDiff_jet_evolution {ι : Type*} [Fintype ι] {E : ℕ → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
    (ν : ℝ) (L : ∀ a, E (a+2) →L[ℝ] E a)
    (D : ∀ a, ι → E (a+1) →L[ℝ] E a)
    (B : ∀ a, E a →L[ℝ] E a →L[ℝ] E a)
    (w : ι → ∀ a, ℝ → E a) (f u : ∀ a, ℝ → E a)
    (hw : ∀ i (k a : ℕ), ContDiff ℝ k (w i a)) (hf : ∀ (k a : ℕ), ContDiff ℝ k (f a))
    (hu : ∀ a, Continuous (u a))
    (hd : ∀ a t, HasDerivAt (u a) (ν • L a (u (a+2) t) +
      (f a t - ∑ i, D a i (B (a+1) (w i (a+1) t) (u (a+1) t)))) t)
    (k a : ℕ) : ContDiff ℝ k (u a) := by
  induction k generalizing a with
  | zero => exact contDiff_zero.mpr (hu a)
  | succ k ih =>
    have hB (i : ι) := ((B (a+1)).contDiff.comp (hw i k (a+1))).clm_apply (ih (a+1))
    have hD (i : ι) := (D a i).contDiff.comp (hB i)
    have hgen := (((L a).contDiff.comp (ih (a+2))).const_smul ν).add
      ((hf k a).sub (ContDiff.sum (s := Finset.univ) (fun i _ => hD i)))
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨_, (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp hgen,
      fun t => (hd a t).hasFDerivAt⟩

end ReasLib
