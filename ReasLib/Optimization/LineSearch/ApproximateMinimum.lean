/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Sun and Yuan, Optimization Theory and Methods, §12.2.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Approximate line minimization with summable errors

At a joint accumulation point of iterates and search directions, the limiting
line profile is minimized at the origin. No assumption on the individual step
lengths or global lower bound on the objective is needed.
-/

public section

open Filter Set Topology

namespace ApproximateLineSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E → ℝ} {x d : ℕ → E} {e : ℕ → ℝ} {δ : ℝ} {a v : E} {φ : ℕ → ℕ}

/-- The tail of the error series compensates the possible merit increases.
Taking two limits, first on the left and then on the right of the comparison,
leaves an exact line minimization statement. -/
theorem isMinOn_of_cluster (hp : Continuous P) (he : Summable e) (hδ : 0 ≤ δ)
    (hstep : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) δ,
      P (x (k + 1)) ≤ P (x k + t • d k) + e k)
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto (x ∘ φ) atTop (𝓝 a))
    (hd : Tendsto (d ∘ φ) atTop (𝓝 v)) :
    IsMinOn (fun t : ℝ => P (a + t • v)) (Icc 0 δ) 0 := by
  let tail (i : ℕ) := ∑' j, e (j + i)
  let u (i : ℕ) := P (x i) + tail i
  have hsplit (i : ℕ) : tail i = e i + tail (i + 1) := by
    have h := he.comp_injective (show Function.Injective (fun j : ℕ => j + i) from
      fun _ _ h => Nat.add_right_cancel h)
    simpa [tail, Function.comp_def, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using h.tsum_eq_zero_add
  have hcomp (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) :
      u (i + 1) ≤ P (x i + t • d i) + tail i := by
    rw [hsplit, ← add_assoc]
    exact add_le_add_left (hstep i t ht) _
  have hant : Antitone u := antitone_nat_of_succ_le fun i => by
    simpa [u] using hcomp i 0 ⟨le_rfl,hδ⟩
  have hz : Tendsto (tail ∘ φ) atTop (𝓝 0) := (tendsto_sum_nat_add e).comp hφ
  have hu : Tendsto (u ∘ φ) atTop (𝓝 (P a)) := by
    simpa [u, Function.comp_def] using (hp.continuousAt.tendsto.comp hx).add hz
  have hfloor (i : ℕ) : P a ≤ u i := by
    apply le_of_tendsto hu
    filter_upwards [hφ.eventually (eventually_ge_atTop i)] with j hj
    exact hant hj
  intro t ht
  have hlim : Tendsto (fun j => P (x (φ j) + t • d (φ j)) + tail (φ j)) atTop
      (𝓝 (P (a + t • v))) := by
    simpa [Function.comp_def] using
      (hp.continuousAt.tendsto.comp (hx.add (hd.const_smul t))).add hz
  simp only [zero_smul, add_zero]
  exact ge_of_tendsto hlim (Eventually.of_forall fun j =>
    (hfloor (φ j + 1)).trans (hcomp _ _ ht))

/-- The one-sided derivative of a minimizing line profile cannot be negative. -/
theorem nonneg_right_deriv {g : ℝ → ℝ} {b : ℝ} (hδ : 0 < δ)
    (hm : IsMinOn g (Icc 0 δ) 0) (hg : HasDerivWithinAt g b (Ici 0) 0) : 0 ≤ b := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    hg.Ioi_of_Ici
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hδ)] with t ht htd
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hm ⟨le_of_lt ht,le_of_lt htd⟩)) (le_of_lt ht)

end ApproximateLineSearch
