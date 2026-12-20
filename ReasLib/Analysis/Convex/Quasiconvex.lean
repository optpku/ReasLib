/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Quasiconvex
public import ReasLib.Analysis.Convex.EReal
public import ReasLib.Data.EReal.Function
public import ReasLib.Order.Minimizer
import ReasLib.Data.EReal.RealBounds
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Convex.StrictQuasiconvex
import Mathlib.Tactic.Linarith

/-!
# Quasiconvexity of extended-real functions

Global quasiconvexity is equivalent to convexity of all real lower
level sets. On the effective domain it can be expressed by bounding
the value along each segment by the maximum of the endpoint values.
The module also gives preservation results and proves that the
minimizer set over a convex constraint set is convex.

For proper functions, strict quasiconvexity gives a strict bound at
interior points of segments with distinct endpoints. Uniform
quasiconvexity strengthens the maximum inequality by a modulus
evaluated at the endpoint distance.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 10.
-/

public section

universe u v w

namespace ERealFunction

variable (𝕜 : Type u) [Semiring 𝕜] [PartialOrder 𝕜]
variable {H : Type v} [AddCommMonoid H] [SMul 𝕜 H]

/-- Global quasiconvexity of an extended-real-valued function is equivalent to convexity of each
real lower level set. -/
theorem quasiconvexOn_univ_iff_convex_lowerLevelSet (f : H → EReal) :
    QuasiconvexOn 𝕜 Set.univ f ↔ ∀ ξ : ℝ, Convex 𝕜 (realSublevelSet f ξ) := by
  constructor
  · intro hf ξ
    change Convex 𝕜 {x | f x ≤ (ξ : EReal)}
    simpa only [Set.mem_univ, true_and] using hf (ξ : EReal)
  · intro h
    refine (convex_univ : Convex 𝕜 (Set.univ : Set H)).quasiconvexOn_of_convex_le ?_
    change ∀ r : EReal, Convex 𝕜 (f ⁻¹' Set.Iic r)
    refine EReal.rec ?_ (fun ξ ↦ h ξ) ?_
    · -- The bottom sublevel is the intersection of all real sublevels.
      rw [preimage_Iic_bot_eq_iInter_realSublevelSets]
      exact convex_iInter h
    · -- The top sublevel is the entire domain.
      simpa using (convex_univ : Convex 𝕜 (Set.univ : Set H))

/-- A Jensen-convex extended-real-valued function on a real module is quasiconvex on
the whole module. -/
theorem IsConvex.quasiconvexOn
    {H : Type u} [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : IsConvex f) : QuasiconvexOn ℝ Set.univ f := by
  refine (quasiconvexOn_univ_iff_convex_lowerLevelSet ℝ f).2 fun ξ ↦
    convex_iff_forall_pos.2 ?_
  intro x hx y hy a b ha hb hab
  have ha_le : a ≤ 1 := hab ▸ le_add_of_nonneg_right hb.le
  have hb_eq : 1 - a = b := sub_eq_iff_eq_add.mpr (by rw [add_comm, hab])
  have hb_coe : (1 - (a : EReal)) = (b : EReal) := by
    rw [← EReal.coe_one, ← EReal.coe_sub, hb_eq]
  have hsum : a * ξ + b * ξ = ξ := by rw [← add_mul, hab, one_mul]
  rw [mem_realSublevelSet]
  calc
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
      simpa only [hb_eq, hb_coe] using hf (x := x) (y := y) ha.le ha_le
    _ ≤ ((a * ξ : ℝ) : EReal) + ((b * ξ : ℝ) : EReal) :=
      add_le_add (ereal_mul_le_mul_of_pos_left ha (mem_realSublevelSet.mp hx))
        (ereal_mul_le_mul_of_pos_left hb (mem_realSublevelSet.mp hy))
    _ = (ξ : EReal) := by rw [← EReal.coe_add, hsum]

end ERealFunction

variable {𝕜 : Type u} {E : Type v} {β : Type w}

section

variable [Semiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
variable [PosSMulMono 𝕜 E] [PartialOrder β]

/-- A monotone or antitone function from a linearly ordered module to a partially ordered type is
quasiconvex on the whole module. -/
theorem QuasiconvexOn.of_monotone_or_antitone
    {f : E → β} (hf : Monotone f ∨ Antitone f) :
    QuasiconvexOn 𝕜 Set.univ f :=
  hf.elim Monotone.quasiconvexOn Antitone.quasiconvexOn

end

section

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β]

/-- Capping a quasiconvex function above by a constant preserves quasiconvexity on the same set. -/
theorem QuasiconvexOn.min_const
    {s : Set E} {f : E → β} (hf : QuasiconvexOn 𝕜 s f) (η : β) :
    QuasiconvexOn 𝕜 s (fun x ↦ min (f x) η) := by
  have hcap : Monotone (fun t : β ↦ min t η) := monotone_id.min monotone_const
  change QuasiconvexOn 𝕜 s ((fun t : β ↦ min t η) ∘ f)
  exact hf.monotone_comp hcap

end

section

universe x

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [CompleteLattice β]

/-- On a convex set, the pointwise supremum of an arbitrary family of quasiconvex functions
into a complete lattice is quasiconvex. -/
theorem Convex.quasiconvexOn_iSup {s : Set E} {I : Type x} {f : I → E → β}
    (hs : Convex 𝕜 s) (hf : ∀ i, QuasiconvexOn 𝕜 s (f i)) :
    QuasiconvexOn 𝕜 s (fun x ↦ ⨆ i, f i x) := by
  intro r
  have hset : {x : E | x ∈ s ∧ (⨆ i, f i x) ≤ r} =
      s ∩ ⋂ i, {x : E | x ∈ s ∧ f i x ≤ r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, iSup_le_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ ⟨hx, h i⟩⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ (h i).2⟩⟩
  rw [hset]
  exact hs.inter (convex_iInter fun i ↦ hf i r)

/-- The pointwise supremum of an arbitrary family of functions into a complete lattice that
are quasiconvex on the whole space is quasiconvex on the whole space. -/
theorem QuasiconvexOn.iSup_univ
    {I : Type x} {f : I → E → β} (hf : ∀ i, QuasiconvexOn 𝕜 Set.univ (f i)) :
    QuasiconvexOn 𝕜 Set.univ (fun x ↦ ⨆ i, f i x) :=
  convex_univ.quasiconvexOn_iSup hf

end

section

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [Preorder β]

/-- The set of feasible global minimizers of a quasiconvex function into a preorder is convex. -/
theorem QuasiconvexOn.convex_constrained_problem_solutions
    {s : Set E} {f : E → β} (hf : QuasiconvexOn 𝕜 s f) :
    Convex 𝕜 (constrained_problem_solutions f s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxS, hxMin⟩ := mem_constrained_problem_solutions_iff_mem_and_forall_le.mp hx
  obtain ⟨hyS, hyMin⟩ := mem_constrained_problem_solutions_iff_mem_and_forall_le.mp hy
  have hfeasible : a • x + b • y ∈ s :=
    (hf (f x) (x := x) ⟨hxS, le_rfl⟩ (y := y) ⟨hyS, hyMin x hxS⟩ ha hb hab).1
  refine mem_constrained_problem_solutions_iff_mem_and_forall_le.mpr ⟨hfeasible, ?_⟩
  intro z hz
  exact (hf (f z) (x := x) ⟨hxS, hxMin z hz⟩ (y := y) ⟨hyS, hyMin z hz⟩ ha hb hab).2

end

/-- An extended-real-valued function is quasiconvex on the whole real module if and only if
every convex combination with coefficient strictly between zero and one of two points in its
effective domain has value at most the maximum of the endpoint values. -/
theorem quasiconvexOn_univ_iff_le_max_on_effective_domain
    {H : Type u} [AddCommMonoid H] [Module ℝ H] {f : H → EReal} :
    QuasiconvexOn ℝ Set.univ f ↔
      ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f →
        ∀ ⦃α : ℝ⦄, α ∈ Set.Ioo (0 : ℝ) 1 →
          f (α • x + (1 - α) • y) ≤ max (f x) (f y) := by
  constructor
  · intro hf x y _ _ α hα
    obtain ⟨_, hmax⟩ := quasiconvexOn_iff_le_max.mp hf
    exact hmax (Set.mem_univ x) (Set.mem_univ y) hα.1.le (sub_nonneg.mpr hα.2.le) (by linarith)
  · intro h
    refine quasiconvexOn_iff_le_max.mpr ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using le_max_right (f x) (f y)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa only [ha1, hb0, one_smul, zero_smul, add_zero] using le_max_left (f x) (f y)
    by_cases hx : x ∈ effective_domain f
    · by_cases hy : y ∈ effective_domain f
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos, by linarith⟩
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        exact h hx hy ha_mem
      · rw [not_mem_effective_domain_iff.mp hy]
        exact le_top.trans (le_max_right _ _)
    · rw [not_mem_effective_domain_iff.mp hx]
      exact le_top.trans (le_max_left _ _)

namespace ERealFunction

section QuasiconvexBridge

variable {H : Type u} [AddCommMonoid H] [Module ℝ H]
variable {f : H → EReal} {C : Set H}

private theorem quasiconvexOn_univ_of_le_max_on_dom_strictCoeffs
    (hineq : ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
      f (α • x + (1 - α) • y) ≤ max (f x) (f y)) :
    QuasiconvexOn ℝ Set.univ f := by
  refine quasiconvexOn_univ_iff_le_max_on_effective_domain.2 ?_
  intro x y hx hy α hα
  exact hineq hx hy hα.1 hα.2

private theorem quasiconvexOn_of_le_max_on_strictCoeffs
    (hC : Convex ℝ C)
    (hineq : ∀ ⦃x y : H⦄, x ∈ C → y ∈ C → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
      f (α • x + (1 - α) • y) ≤ max (f x) (f y)) :
    QuasiconvexOn ℝ C f := by
  refine quasiconvexOn_iff_le_max.2 ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simp [ha0, hb1]
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simp [hb0, ha1]
  have ha_pos : 0 < a := lt_of_le_of_ne ha <| Ne.symm ha0
  have hb_pos : 0 < b := lt_of_le_of_ne hb <| Ne.symm hb0
  have ha_lt_one : a < 1 := by
    linarith
  have hb_eq : b = 1 - a := by linarith
  simpa [hb_eq] using hineq hx hy ha_pos ha_lt_one

end QuasiconvexBridge

section Strict

variable {H : Type u} [AddCommMonoid H] [Module ℝ H]
variable {f : H → EReal}

/-- A proper function is strictly quasiconvex when every strict convex
combination of two distinct points of `effective_domain f` has value strictly below the larger
endpoint value. -/
@[expose] def StrictlyQuasiconvex (f : H → EReal) : Prop :=
  IsProperExtendedRealFunction f ∧
    ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f → x ≠ y →
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        f (α • x + (1 - α) • y) < max (f x) (f y)

/-- A strictly quasiconvex function is proper. -/
theorem StrictlyQuasiconvex.isProper (hf : StrictlyQuasiconvex f) : IsProperExtendedRealFunction f :=
  hf.1

/-- A strictly quasiconvex function satisfies its defining strict max inequality on `effective_domain f`. -/
-- Proof sketch: unfold `StrictlyQuasiconvex` and apply the final conjunct.
theorem StrictlyQuasiconvex.ineq
    (hf : StrictlyQuasiconvex f) {x y : H} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (hxy : x ≠ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f (α • x + (1 - α) • y) < max (f x) (f y) :=
  hf.2 hx hy hxy hα0 hα1

/-- A strictly quasiconvex function is quasiconvex on the whole module. -/
theorem StrictlyQuasiconvex.quasiconvexOn
    (hf : StrictlyQuasiconvex f) :
    QuasiconvexOn ℝ Set.univ f := by
  refine quasiconvexOn_univ_of_le_max_on_dom_strictCoeffs ?_
  intro x y hx hy α hα0 hα1
  by_cases hxy : x = y
  · subst y
    rw [← add_smul, add_sub_cancel, one_smul]
    simp
  · exact (hf.ineq hx hy hxy hα0 hα1).le

/-- Composing a real-valued function whose extended-real lift is strictly quasiconvex with a
strictly increasing function on its range preserves strict quasiconvexity of the lift. -/
theorem strictlyQuasiconvex_comp_strictMono_range
    {f : H → ℝ} {φ : Set.range f → ℝ}
    (hf : StrictlyQuasiconvex f.toEReal) (hφ : StrictMono φ) :
    StrictlyQuasiconvex (φ ∘ Set.rangeFactorization f).toEReal := by
  refine ⟨Function.toEReal_isProper _, ?_⟩
  intro x y _ _ hxy α hα0 hα1
  let z := α • x + (1 - α) • y
  -- Compare the interior point with an endpoint before applying the range map.
  have hstrict : f.toEReal z < max (f.toEReal x) (f.toEReal y) :=
    hf.ineq (mem_effective_domain.mpr (EReal.coe_lt_top (f x)))
      (mem_effective_domain.mpr (EReal.coe_lt_top (f y))) hxy hα0 hα1
  apply lt_max_iff.mpr
  rcases lt_max_iff.mp hstrict with hx | hy
  · exact Or.inl (EReal.coe_lt_coe_iff.mpr
      (hφ (a := Set.rangeFactorization f z) (b := Set.rangeFactorization f x)
        (EReal.coe_lt_coe_iff.mp hx)))
  · exact Or.inr (EReal.coe_lt_coe_iff.mpr
      (hφ (a := Set.rangeFactorization f z) (b := Set.rangeFactorization f y)
        (EReal.coe_lt_coe_iff.mp hy)))

/-- If composing a real-valued function with a monotone function on its range yields a strictly
convex function on the whole real module, the original function's extended-real lift is strictly
quasiconvex. -/
theorem strictlyQuasiconvex_of_strictConvexOn_comp_range
    {f : H → ℝ} {φ : Set.range f → ℝ} (hφ : Monotone φ)
    (hcomp : StrictConvexOn ℝ Set.univ (φ ∘ Set.rangeFactorization f)) :
    StrictlyQuasiconvex f.toEReal := by
  -- The finite lift is proper. Strict Jensen bounds the interior value by the endpoint average.
  refine ⟨Function.toEReal_isProper f, ?_⟩
  intro x y _ _ hxy α hα0 hα1
  let ψ : H → ℝ := φ ∘ Set.rangeFactorization f
  let z := α • x + (1 - α) • y
  have hβ : 0 < 1 - α := sub_pos.mpr hα1
  have hsum : α + (1 - α) = 1 := add_sub_cancel α 1
  have hJensen : ψ z < α • ψ x + (1 - α) • ψ y :=
    hcomp.2 (Set.mem_univ x) (Set.mem_univ y) hxy hα0 hβ hsum
  have havg : α • ψ x + (1 - α) • ψ y ≤ max (ψ x) (ψ y) :=
    (convex_Iic (𝕜 := ℝ) (max (ψ x) (ψ y)))
      (Set.mem_Iic.mpr (le_max_left (ψ x) (ψ y)))
      (Set.mem_Iic.mpr (le_max_right (ψ x) (ψ y))) hα0.le hβ.le hsum
  -- Monotonicity reflects the strict comparison with the chosen endpoint back to the range.
  apply lt_max_iff.mpr
  rcases lt_max_iff.mp (hJensen.trans_le havg) with hx | hy
  · exact Or.inl (EReal.coe_lt_coe_iff.mpr
      (hφ.reflect_lt (a := Set.rangeFactorization f z) (b := Set.rangeFactorization f x) hx))
  · exact Or.inr (EReal.coe_lt_coe_iff.mpr
      (hφ.reflect_lt (a := Set.rangeFactorization f z) (b := Set.rangeFactorization f y) hy))

end Strict

/-- A proper extended-real-valued function on the real line is strictly quasiconvex if it is
strictly increasing on its convex effective domain. The strict max inequality follows by comparing
the interior combination, which stays in the domain, with the larger endpoint. -/
theorem StrictlyQuasiconvex.of_strictMonoOn {f : ℝ → EReal}
    (hproper : IsProperExtendedRealFunction f) (hdom : Convex ℝ (effective_domain f))
    (hf : StrictMonoOn f (effective_domain f)) : StrictlyQuasiconvex f := by
  refine ⟨hproper, ?_⟩
  intro x y hx hy hxy α hα0 hα1
  exact (hf.strictQuasiconvexOn hdom).2 hx hy hxy hα0 (sub_pos.mpr hα1) (add_sub_cancel _ _)

/-- A proper extended-real-valued function on the real line is strictly quasiconvex if it is
strictly decreasing on its convex effective domain. The strict max inequality follows by comparing
the interior combination, which stays in the domain, with the smaller endpoint, where the function
has the larger value. -/
theorem StrictlyQuasiconvex.of_strictAntiOn {f : ℝ → EReal}
    (hproper : IsProperExtendedRealFunction f) (hdom : Convex ℝ (effective_domain f))
    (hf : StrictAntiOn f (effective_domain f)) : StrictlyQuasiconvex f := by
  refine ⟨hproper, ?_⟩
  intro x y hx hy hxy α hα0 hα1
  exact (hf.strictQuasiconvexOn hdom).2 hx hy hxy hα0 (sub_pos.mpr hα1) (add_sub_cancel _ _)

/-- A proper extended-real-valued function on the real line is strictly quasiconvex if it is
strictly increasing or strictly decreasing on its convex effective domain. -/
theorem StrictlyQuasiconvex.of_strictMonoOn_or_strictAntiOn {f : ℝ → EReal}
    (hproper : IsProperExtendedRealFunction f) (hdom : Convex ℝ (effective_domain f))
    (hf : StrictMonoOn f (effective_domain f) ∨ StrictAntiOn f (effective_domain f)) :
    StrictlyQuasiconvex f :=
  hf.elim (StrictlyQuasiconvex.of_strictMonoOn hproper hdom)
    (StrictlyQuasiconvex.of_strictAntiOn hproper hdom)

section Modulus

variable {φ : NNReal → EReal}

/-- A monotone modulus that vanishes only at `0` is nonnegative. -/
private theorem modulus_nonneg
    (hφ_mono : Monotone φ) (hφ_zero : ∀ r : NNReal, φ r = 0 ↔ r = 0) (r : NNReal) :
    0 ≤ φ r := by
  rw [← (hφ_zero 0).2 rfl]
  exact hφ_mono bot_le

variable {H : Type u} [NormedAddCommGroup H]
private theorem modulusTerm_nonneg
    (hφ_mono : Monotone φ) (hφ_zero : ∀ r : NNReal, φ r = 0 ↔ r = 0)
    {α : ℝ} (hα_nonneg : 0 ≤ α * (1 - α)) (x y : H) :
    (0 : EReal) ≤ ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ := by
  exact EReal.mul_nonneg (EReal.coe_nonneg.mpr hα_nonneg) (modulus_nonneg hφ_mono hφ_zero _)

end Modulus

section Uniform

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {f : H → EReal} {φ : NNReal → EReal}

/-- A proper function is uniformly quasiconvex with modulus `φ` when `φ`
is increasing, vanishes only at `0`, and the modulus-corrected maximum inequality holds for
endpoints in `effective_domain f`. -/
@[expose] def UniformlyQuasiconvex (f : H → EReal) (φ : NNReal → EReal) : Prop :=
  IsProperExtendedRealFunction f ∧
    Monotone φ ∧
    (∀ r : NNReal, φ r = 0 ↔ r = 0) ∧
    ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f →
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        f (α • x + (1 - α) • y) +
            ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ ≤
          max (f x) (f y)

/-- A uniformly quasiconvex function is proper. -/
theorem UniformlyQuasiconvex.isProper
    (hf : UniformlyQuasiconvex f φ) :
    IsProperExtendedRealFunction f :=
  hf.1

/-- A uniformly quasiconvex modulus is monotone. -/
theorem UniformlyQuasiconvex.monotone
    (hf : UniformlyQuasiconvex f φ) :
    Monotone φ :=
  hf.2.1

/-- A uniformly quasiconvex modulus vanishes exactly at `0`. -/
theorem UniformlyQuasiconvex.modulus_eq_zero_iff
    (hf : UniformlyQuasiconvex f φ) (r : NNReal) :
    φ r = 0 ↔ r = 0 :=
  hf.2.2.1 r

/-- A uniformly quasiconvex function satisfies its defining max inequality on `effective_domain f`. -/
-- Proof sketch: unfold `UniformlyQuasiconvex` and apply the final conjunct.
theorem UniformlyQuasiconvex.ineq
    (hf : UniformlyQuasiconvex f φ)
    {x y : H} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f (α • x + (1 - α) • y) +
        ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ ≤
      max (f x) (f y) :=
  hf.2.2.2 hx hy hα0 hα1

/-- A uniformly quasiconvex function is quasiconvex on the whole space. -/
theorem UniformlyQuasiconvex.quasiconvexOn
    (hf : UniformlyQuasiconvex f φ) :
    QuasiconvexOn ℝ Set.univ f := by
  refine quasiconvexOn_univ_of_le_max_on_dom_strictCoeffs ?_
  intro x y hx hy α hα0 hα1
  have hα_nonneg : 0 ≤ α * (1 - α) :=
    mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
  have hterm_nonneg : (0 : EReal) ≤ ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ :=
    modulusTerm_nonneg hf.monotone hf.modulus_eq_zero_iff hα_nonneg x y
  calc
    f (α • x + (1 - α) • y)
        ≤ f (α • x + (1 - α) • y) + ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ :=
      le_add_of_nonneg_right hterm_nonneg
    _ ≤ max (f x) (f y) :=
      hf.ineq hx hy hα0 hα1

/-- For a positive real slope `ν`, the extended-real lift of `x ↦ ν * x` is uniformly
quasiconvex on the real line with modulus `t ↦ ν * t` on the nonnegative reals. -/
theorem uniformlyQuasiconvex_const_mul (ν : ℝ) (hν : 0 < ν) :
    UniformlyQuasiconvex (fun x : ℝ ↦ ν * x).toEReal
      (fun t : NNReal ↦ (ν * (t : ℝ) : EReal)) := by
  refine ⟨Function.toEReal_isProper _, ?_, ?_, ?_⟩
  · intro r s hrs
    exact EReal.coe_le_coe (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hrs) hν.le)
  · intro r
    change ((ν * (r : ℝ) : ℝ) : EReal) = 0 ↔ r = 0
    rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, mul_eq_zero, or_iff_right hν.ne',
      NNReal.coe_eq_zero]
  · intro x y _ _ α hα0 hα1
    simp only [Function.toEReal_apply, smul_eq_mul, coe_nnnorm, Real.norm_eq_abs,
      ← EReal.coe_mul, ← EReal.coe_add]
    have hβ : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    -- The distance correction is at most the gap to the larger endpoint value.
    by_cases hxy : x ≤ y
    · have hgap : 0 ≤ y - x := sub_nonneg.mpr hxy
      rw [abs_sub_comm x y, abs_of_nonneg hgap]
      apply le_max_of_le_right
      apply EReal.coe_le_coe
      calc
        ν * (α * x + (1 - α) * y) + α * (1 - α) * (ν * (y - x))
            ≤ ν * (α * x + (1 - α) * y) + α * (ν * (y - x)) := by
              exact add_le_add_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right hα0.le (sub_le_self 1 hα0.le))
                  (mul_nonneg hν.le hgap)) _
        _ = ν * y := by ring
    · have hgap : 0 ≤ x - y := sub_nonneg.mpr (le_of_not_ge hxy)
      rw [abs_of_nonneg hgap]
      apply le_max_of_le_left
      apply EReal.coe_le_coe
      calc
        ν * (α * x + (1 - α) * y) + α * (1 - α) * (ν * (x - y))
            ≤ ν * (α * x + (1 - α) * y) + (1 - α) * (ν * (x - y)) := by
              exact add_le_add_right
                (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hβ hα1.le)
                  (mul_nonneg hν.le hgap)) _
        _ = ν * x := by ring

end Uniform

section StrictOn

variable {H : Type u} [AddCommMonoid H] [Module ℝ H]
variable {f : H → EReal} {C : Set H}

/-- A proper function is strictly quasiconvex on `C` when `C` is a subset of
`effective_domain f` and the strict max inequality holds for every two distinct points of `C`. -/
@[expose] def StrictlyQuasiconvexOn (f : H → EReal) (C : Set H) : Prop :=
  IsProperExtendedRealFunction f ∧
    C ⊆ effective_domain f ∧
    ∀ ⦃x y : H⦄, x ∈ C → y ∈ C → x ≠ y →
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        f (α • x + (1 - α) • y) < max (f x) (f y)

/-- A strictly quasiconvex-on function is proper. -/
theorem StrictlyQuasiconvexOn.isProper
    (hf : StrictlyQuasiconvexOn f C) :
    IsProperExtendedRealFunction f :=
  hf.1

/-- A strictly quasiconvex-on set is contained in `effective_domain f`. -/
theorem StrictlyQuasiconvexOn.subset_dom
    (hf : StrictlyQuasiconvexOn f C) :
    C ⊆ effective_domain f :=
  hf.2.1

/-- A function strictly quasiconvex on `C` satisfies the defining strict max inequality on `C`. -/
-- Proof sketch: unfold `StrictlyQuasiconvexOn` and apply the final conjunct.
theorem StrictlyQuasiconvexOn.ineq
    (hf : StrictlyQuasiconvexOn f C)
    {x y : H} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f (α • x + (1 - α) • y) < max (f x) (f y) :=
  hf.2.2 hx hy hxy hα0 hα1

/-- A function strictly quasiconvex on a convex set `C` is quasiconvex on `C`. -/
theorem StrictlyQuasiconvexOn.quasiconvexOn
    (hC : Convex ℝ C) (hf : StrictlyQuasiconvexOn f C) :
    QuasiconvexOn ℝ C f := by
  refine quasiconvexOn_of_le_max_on_strictCoeffs hC ?_
  intro x y hx hy α hα0 hα1
  by_cases hxy : x = y
  · subst y
    rw [← add_smul, add_sub_cancel, one_smul]
    simp
  · exact (hf.ineq hx hy hxy hα0 hα1).le

end StrictOn

section UniformOn

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {f : H → EReal} {C : Set H} {φ : NNReal → EReal}

/-- A proper function is uniformly quasiconvex on `C` with modulus `φ`
when `C` is a subset of `effective_domain f`, `φ` is increasing, vanishes only at `0`, and the
modulus-corrected maximum inequality holds for endpoints in `C`. -/
@[expose] def UniformlyQuasiconvexOn (f : H → EReal) (C : Set H) (φ : NNReal → EReal) : Prop :=
  IsProperExtendedRealFunction f ∧
    C ⊆ effective_domain f ∧
    Monotone φ ∧
    (∀ r : NNReal, φ r = 0 ↔ r = 0) ∧
    ∀ ⦃x y : H⦄, x ∈ C → y ∈ C →
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        f (α • x + (1 - α) • y) +
            ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ ≤
          max (f x) (f y)

/-- A uniformly quasiconvex-on function is proper. -/
theorem UniformlyQuasiconvexOn.isProper
    (hf : UniformlyQuasiconvexOn f C φ) :
    IsProperExtendedRealFunction f :=
  hf.1

/-- A uniformly quasiconvex-on set is contained in `effective_domain f`. -/
theorem UniformlyQuasiconvexOn.subset_dom
    (hf : UniformlyQuasiconvexOn f C φ) :
    C ⊆ effective_domain f :=
  hf.2.1

/-- A uniformly quasiconvex-on modulus is monotone. -/
theorem UniformlyQuasiconvexOn.monotone
    (hf : UniformlyQuasiconvexOn f C φ) :
    Monotone φ :=
  hf.2.2.1

/-- A uniformly quasiconvex-on modulus vanishes exactly at `0`. -/
theorem UniformlyQuasiconvexOn.modulus_eq_zero_iff
    (hf : UniformlyQuasiconvexOn f C φ) (r : NNReal) :
    φ r = 0 ↔ r = 0 :=
  hf.2.2.2.1 r

/-- A function uniformly quasiconvex on `C` satisfies the defining max inequality on `C`. -/
-- Proof sketch: unfold `UniformlyQuasiconvexOn` and apply the final conjunct.
theorem UniformlyQuasiconvexOn.ineq
    (hf : UniformlyQuasiconvexOn f C φ)
    {x y : H} (hx : x ∈ C) (hy : y ∈ C) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f (α • x + (1 - α) • y) +
        ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ ≤
      max (f x) (f y) :=
  hf.2.2.2.2 hx hy hα0 hα1

/-- A function uniformly quasiconvex on a convex set `C` is quasiconvex on `C`. -/
theorem UniformlyQuasiconvexOn.quasiconvexOn
    (hC : Convex ℝ C) (hf : UniformlyQuasiconvexOn f C φ) :
    QuasiconvexOn ℝ C f := by
  refine quasiconvexOn_of_le_max_on_strictCoeffs hC ?_
  intro x y hx hy α hα0 hα1
  have hα_nonneg : 0 ≤ α * (1 - α) :=
    mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
  have hterm_nonneg : (0 : EReal) ≤ ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ :=
    modulusTerm_nonneg hf.monotone hf.modulus_eq_zero_iff hα_nonneg x y
  calc
    f (α • x + (1 - α) • y)
        ≤ f (α • x + (1 - α) • y) + ((α * (1 - α) : ℝ) : EReal) * φ ‖x - y‖₊ :=
      le_add_of_nonneg_right hterm_nonneg
    _ ≤ max (f x) (f y) :=
      hf.ineq hx hy hα0 hα1

end UniformOn

end ERealFunction
