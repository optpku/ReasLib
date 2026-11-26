module

public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Analysis.Convex.ProperFunction
import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

noncomputable section

open Filter
open scoped Gradient Topology

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ψ ω : E → EReal} {a b : E}

/-- The second-prox objective formed by adding the Bregman term at a base point to a penalty. -/
def secondProxObjective (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦ ψ x + B[ω] x b

namespace SecondProxObjective

/-- Evaluating the second-prox objective gives the penalty plus its Bregman term. -/
@[simp] theorem apply (ψ ω : E → EReal) (b x : E) :
    secondProxObjective ψ ω b x = ψ x + B[ω] x b :=
  rfl

/-- The finite Bregman term does not change the effective domain of the penalty. -/
@[simp] theorem effectiveDomain (ψ ω : E → EReal) (b : E) :
    effective_domain (secondProxObjective ψ ω b) = effective_domain ψ := by
  ext x
  rw [mem_effective_domain, mem_effective_domain, apply]
  constructor
  · intro hx
    rw [lt_top_iff_ne_top] at hx ⊢
    intro hψx
    apply hx
    rw [hψx]
    exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
  · intro hx
    exact EReal.add_lt_top hx.ne (EReal.coe_ne_top _)

/-- A global minimizer of the second-prox objective for a proper penalty lies in the penalty's
    effective domain. -/
theorem minimizer_mem_effective_domain
    (hψ : IsProperExtendedRealFunction ψ)
    (ha : IsMinOn (secondProxObjective ψ ω b) Set.univ a) :
    a ∈ effective_domain ψ := by
  rcases hψ.effective_domain_nonempty with ⟨x, hx⟩
  rw [← effectiveDomain ψ ω b] at hx ⊢
  exact lt_of_le_of_lt (isMinOn_univ_iff.mp ha x) hx

end SecondProxObjective

/-- At a global second-prox minimizer `a` in the domain of a proper convex penalty `ψ`,
differentiability of the real part of `ω` at `a` gives a first-order comparison along the
segment to any `u` in the domain of `ψ`. The gradient difference between the base point `b`
and `a`, paired with `u - a`, is bounded by the real penalty difference. -/
lemma secondProxOptimality_real_of_differentiableAt
    {ψ : E → EReal} {a b u : E}
    (hψ_proper : IsProperExtendedRealFunction ψ)
    (hψ_convex : is_convex_function ψ)
    (hmin : IsMinOn (secondProxObjective ψ ω b) Set.univ a)
    (ha : a ∈ effective_domain ψ) (hu : u ∈ effective_domain ψ)
    (hω_diff : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) a) :
    inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) b) - (∇ (fun z ↦ (ω z).toReal) a))
        (u - a) ≤
      (ψ u).toReal - (ψ a).toReal := by
  let line : ℝ → E := fun r ↦ (1 - r) • a + r • u
  have hconv : ConvexOn ℝ (effective_domain ψ) (fun z ↦ (ψ z).toReal) :=
    convexOn_toReal_of_is_convex_function hψ_convex (fun z _ ↦ hψ_proper.ne_bot z)
  have hBderiv : HasFDerivAt (fun z ↦ B[ω] z b)
      (InnerProductSpace.toDual ℝ E
        ((∇ (fun z ↦ (ω z).toReal) a) - (∇ (fun z ↦ (ω z).toReal) b))) a := by
    have hpot := hω_diff.hasGradientAt.hasFDerivAt
    have hlin : HasFDerivAt
        (fun z : E ↦ inner ℝ (∇ (fun w ↦ (ω w).toReal) b) z)
        (InnerProductSpace.toDual ℝ E (∇ (fun w ↦ (ω w).toReal) b)) a :=
      (InnerProductSpace.toDual ℝ E (∇ (fun w ↦ (ω w).toReal) b)).hasFDerivAt
    have hdisp : HasFDerivAt
        (fun z : E ↦ inner ℝ (∇ (fun w ↦ (ω w).toReal) b) (z - b))
        (InnerProductSpace.toDual ℝ E (∇ (fun w ↦ (ω w).toReal) b)) a := by
      simpa [inner_sub_right] using
        hlin.sub_const (inner ℝ (∇ (fun w ↦ (ω w).toReal) b) b)
    simpa [bregmanDistance_def, map_sub] using!
      (hpot.sub_const ((ω b).toReal)).sub hdisp
  have hlineDeriv : HasLineDerivAt ℝ (fun z ↦ B[ω] z b)
      (inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) a) - (∇ (fun z ↦ (ω z).toReal) b))
        (u - a)) a (u - a) := by
    simpa [InnerProductSpace.toDual_apply_apply, inner_sub_left] using
      hBderiv.hasLineDerivAt (u - a)
  have hslope :
      Tendsto (fun r : ℝ ↦ (B[ω] (line r) b - B[ω] a b) / r)
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) a) - (∇ (fun z ↦ (ω z).toReal) b))
          (u - a))) := by
    simpa [line, sub_eq_add_neg, add_smul, smul_sub, add_comm, add_left_comm, add_assoc,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hlineDeriv.tendsto_slope_zero_right
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Ioi (0 : ℝ))
  have hlt1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 := by
    simpa [Set.mem_Iio] using!
      (show Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) from
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hpointwise :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        -((B[ω] (line r) b - B[ω] a b) / r) ≤
          (ψ u).toReal - (ψ a).toReal := by
    filter_upwards [hpos, hlt1] with r hr hr1
    have hr0 : 0 ≤ 1 - r := by linarith
    have hz : line r ∈ effective_domain ψ := by
      exact hconv.1 ha hu hr0 hr.le (by linarith)
    have hconvex_value :
        (ψ (line r)).toReal ≤ (1 - r) * (ψ a).toReal + r * (ψ u).toReal := by
      simpa [line, smul_eq_mul] using hconv.2 ha hu hr0 hr.le (by linarith)
    have hminE := (isMinOn_iff.mp hmin) (line r) (by simp)
    have ha_eq : ψ a = (((ψ a).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp ha).ne (hψ_proper.ne_bot a)).symm
    have hz_eq : ψ (line r) = (((ψ (line r)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hz).ne (hψ_proper.ne_bot (line r))).symm
    have hminR :
        (ψ a).toReal + B[ω] a b ≤ (ψ (line r)).toReal + B[ω] (line r) b := by
      rw [SecondProxObjective.apply, SecondProxObjective.apply, ha_eq, hz_eq,
        ← EReal.coe_add, ← EReal.coe_add] at hminE
      exact EReal.coe_le_coe_iff.mp hminE
    rw [show -((B[ω] (line r) b - B[ω] a b) / r) =
      (-(B[ω] (line r) b - B[ω] a b)) / r by ring]
    apply (div_le_iff₀ hr).2
    nlinarith
  have hnegSlope :
      Tendsto (fun r : ℝ ↦ -((B[ω] (line r) b - B[ω] a b) / r))
        (𝓝[>] (0 : ℝ))
        (𝓝 (-inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) a) - (∇ (fun z ↦ (ω z).toReal) b))
          (u - a))) := hslope.neg
  have hlimit := le_of_tendsto_of_tendsto hnegSlope tendsto_const_nhds hpointwise
  simpa [inner_sub_left] using hlimit

end
