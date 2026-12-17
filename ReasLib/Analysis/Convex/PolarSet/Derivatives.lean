/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.PolarSet.Transport
public import ReasLib.Analysis.Calculus.CompactIntegral
import Mathlib.Tactic.Ring

/-!
# Derivatives of the volume of a moving polar

The integration domain remains fixed at the original polar. Each derivative
inserts a factor of the linear observable and raises the denominator exponent.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PolarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Q : Set E} {x : E}

/-- The moving polar has C³ volume at any interior center with compact polar. -/
theorem contDiffAt_volume (hx : x ∈ interior Q) (hc : IsCompact (polarSetAt Q x)) :
    ContDiffAt ℝ 3 (fun z => volume.real (polarSetAt Q z)) x := by
  let f : E × E → ℝ := fun p => (1 - ⟪p.1 - x, p.2⟫)⁻¹ ^ (Module.finrank ℝ E + 1)
  have h : ∀ z ∈ interior Q, ∀ y ∈ polarSetAt Q x, ContDiffAt ℝ 4 f (z,y) := by
    intro z hz y hy
    have hh : ContDiffAt ℝ 4 (fun p : E × E => 1 - ⟪p.1 - x, p.2⟫) (z,y) := by
      exact contDiffAt_const.sub (((contDiffAt_fst.sub contDiffAt_const).inner ℝ contDiffAt_snd))
    exact (hh.inv (denom_pos hz hy).ne').pow _
  refine (contDiffAt_three_integral_compact (μ := volume) hc isOpen_interior h hx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with z hz using volume_eq_integral hx hz

private def kernel (h : E) (n k : ℕ) (a : ℝ) (p : ℝ × E) : ℝ :=
  a * ⟪h, p.2⟫ ^ k * (1 - p.1 * ⟪h, p.2⟫)⁻¹ ^ (n+1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem kernel_cont (h : E) (n k : ℕ) (a t : ℝ) (y : E)
    (hp : 0 < 1 - t * ⟪h, y⟫) : ContinuousAt (kernel h n k a) (t,y) := by
  unfold kernel
  have hn : 1 - (t,y).1 * ⟪h, (t,y).2⟫ ≠ 0 := hp.ne'
  fun_prop (disch := exact hn)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem kernel_deriv (h : E) (n k : ℕ) (a t : ℝ) (y : E)
    (hp : 0 < 1 - t * ⟪h, y⟫) :
    HasDerivAt (fun s => kernel h n k a (s,y))
      (kernel h (n+1) (k+1) (a * (n+1)) (t,y)) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - s * ⟪h,y⟫) (-⟪h,y⟫) t := by
    simpa using ((hasDerivAt_id' t).mul_const ⟪h,y⟫).const_sub 1
  convert (((hd.inv hp.ne').pow (n+1)).const_mul (a * ⟪h,y⟫ ^ k)) using 1
  all_goals try rfl
  simp only [kernel, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.inv_apply,
    div_eq_mul_inv]
  rw [← inv_pow]
  simp only [pow_succ]
  ring

private def moment (A : Set E) (h : E) (n k : ℕ) (a t : ℝ) : ℝ :=
  ∫ y in A, kernel h n k a (t,y)

private theorem moment_zero (A : Set E) (h : E) (n k : ℕ) (a : ℝ) :
    moment A h n k a 0 = a * ∫ y in A, ⟪h,y⟫ ^ k := by
  simp [moment, kernel, integral_const_mul]

private theorem moment_deriv (h : E) (n k : ℕ) (a : ℝ) (hc : IsCompact (polarSetAt Q x))
    {t : ℝ} (ht : x + t • h ∈ interior Q) :
    HasDerivAt (moment (polarSetAt Q x) h n k a)
      (moment (polarSetAt Q x) h (n+1) (k+1) (a * (n+1)) t) t := by
  let V := {s : ℝ | x + s • h ∈ interior Q}
  have hv : V ∈ 𝓝 t := (show ContinuousAt (fun s : ℝ => x + s • h) t by fun_prop)
    (isOpen_interior.mem_nhds ht)
  have hp (s) (hs : s ∈ V) (y) (hy : y ∈ polarSetAt Q x) : 0 < 1 - s * ⟪h,y⟫ := by
    change x + s • h ∈ interior Q at hs
    simpa [real_inner_smul_left] using denom_pos hs hy
  exact hasDerivAt_integral_compact hc hv
    (fun s hs y hy => kernel_cont h n k a s y (hp s hs y hy))
    (fun s hs y hy => kernel_cont h (n+1) (k+1) (a * (n+1)) s y (hp s hs y hy))
    (fun s hs y hy => kernel_deriv h n k a s y (hp s hs y hy))

/-- First three volume derivatives at the center, in terms of raw moments. -/
theorem volume_derivatives (hx : x ∈ interior Q) (hc : IsCompact (polarSetAt Q x)) (h : E) :
    let A := polarSetAt Q x
    let N := (Module.finrank ℝ E : ℝ) + 1
    let V := fun t : ℝ => volume.real (polarSetAt Q (x + t • h))
    ∃ g j k : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt V (g t) t ∧ HasDerivAt g (j t) t ∧ HasDerivAt j (k t) t) ∧
      g 0 = N * (∫ y in A, ⟪h,y⟫) ∧
      j 0 = N * (N+1) * (∫ y in A, ⟪h,y⟫^2) ∧
      k 0 = N * (N+1) * (N+2) * (∫ y in A, ⟪h,y⟫^3) := by
  let n := Module.finrank ℝ E
  let A := polarSetAt Q x
  let M := moment A h
  let c := (1:ℝ) * (n+1)
  let d := c * ((↑(n+1 : ℕ) : ℝ) + 1)
  let e := d * ((↑(n+1+1 : ℕ) : ℝ) + 1)
  refine ⟨M (n+1) 1 c, M (n+1+1) 2 d, M (n+1+1+1) 3 e, ?_, ?_, ?_, ?_⟩
  · have ho : IsOpen {s : ℝ | x + s • h ∈ interior Q} :=
      isOpen_interior.preimage (by fun_prop)
    filter_upwards [ho.mem_nhds (x := 0) (by simpa using hx)] with t ht
    refine ⟨(moment_deriv h n 0 1 hc ht).congr_of_eventuallyEq ?_,
      moment_deriv h _ _ _ hc ht, moment_deriv h _ _ _ hc ht⟩
    filter_upwards [ho.mem_nhds ht] with s hs
    change x + s • h ∈ interior Q at hs
    rw [volume_eq_integral hx hs]
    simp [moment, kernel, real_inner_smul_left, n]
  · simp [M, moment_zero, c, n, A]
  · simp [M, moment_zero, d, c, n, A]
  · simp only [M, moment_zero, e, d, c, n, A, Nat.cast_add, Nat.cast_one]
    ring

end PolarVolume
