/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HilbertSum
public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Analysis.Normed.Lp.CoordinateSlice
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Convex functions on finite Hilbert direct sums

Summing the coordinate functions on a finite Hilbert direct sum gives a function
whose effective domain consists of vectors with every coordinate in the corresponding
effective domain. Finite sums preserve lower semicontinuity and membership in
`Γ₀`. For proper coordinate functions, Jensen convexity on the effective domain
and strict convexity each hold for the sum exactly when they hold in every
coordinate.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace ERealFunction

variable {I : Type v} [Fintype I]
variable {H : I → Type u} [∀ i, NormedAddCommGroup (H i)]

/-- The direct-sum function attached to a finite family of above-bottom coordinate functions on a Hilbert
direct sum is the pointwise sum of the coordinate values. -/
noncomputable def directSumFunction (f : ∀ i, H i → Set.Ioi (⊥ : EReal)) :
    lp H 2 → Set.Ioi (⊥ : EReal) :=
  fun x ↦ ⟨∑ i, (f i (x i) : EReal), EReal.fintype_sum_mem_Ioi_bot (fun i ↦ f i (x i))⟩

/-- Coercing `directSumFunction` to `EReal` recovers the ordinary finite sum of the coordinate
functions. -/
@[simp] theorem directSumFunction_apply (f : ∀ i, H i → Set.Ioi (⊥ : EReal)) (x : lp H 2) :
    (directSumFunction f x : EReal) = ∑ i, (f i (x i) : EReal) := rfl

/-- A point is in the effective domain of the finite direct sum exactly when each coordinate
is in the effective domain of its summand. -/
theorem directSumFunction_mem_effectiveDomain_iff
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal)) (x : lp H 2) :
    x ∈ effectiveDomain (directSumFunction f) ↔ ∀ i, x i ∈ effectiveDomain (f i) := by
  rw [mem_effectiveDomain_iff, directSumFunction_apply]
  simpa only [mem_effective_domain, Finset.mem_univ, true_implies, mem_effectiveDomain_iff] using
    (mem_effectiveDomain_finset_sumOn_iff_forall
      (fun i (y : lp H 2) ↦ (f i (y i) : EReal)) Finset.univ
      (fun i _ y ↦ (f i (y i)).2.ne') x)

/-- Lower semicontinuity is preserved by the finite direct sum of the
coordinate functions. -/
-- Proof sketch: compose each coordinate function with the continuous coordinate projection on
-- `lp H 2`, then apply the finite-sum lower-semicontinuity theorem.
theorem directSumFunction_lowerSemicontinuous
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hlsc : ∀ i, LowerSemicontinuous (fun x : H i ↦ (f i x : EReal))) :
    LowerSemicontinuous (fun x : lp H 2 ↦ (directSumFunction f x : EReal)) := by
  have hterm : ∀ i, LowerSemicontinuous (fun x : lp H 2 ↦ (f i (x i) : EReal)) := by
    intro i
    have hcont : Continuous (fun x : lp H 2 ↦ x i) := by
      exact (continuous_apply i).comp (lp.uniformContinuous_coe (E := H) (p := 2)).continuous
    change LowerSemicontinuous ((fun y : H i ↦ (f i y : EReal)) ∘ fun x : lp H 2 ↦ x i)
    simpa [Function.comp] using (hlsc i).comp hcont
  have hsum :
      LowerSemicontinuous (fun x : lp H 2 ↦ ∑ i, (f i (x i) : EReal)) := by
    exact lowerSemicontinuous_finset_sum_ereal Finset.univ
      (fun i (x : lp H 2) ↦ (f i (x i) : EReal)) (fun i _ ↦ hterm i)
  simpa only [directSumFunction_apply] using hsum

variable [∀ i, InnerProductSpace ℝ (H i)] in
/-- The `EReal` coercion of `directSumFunction` agrees with the finite-branch specialization of the
general Hilbert direct-sum function. -/
-- Proof sketch: unfold `directSumFunction`, then simplify the finite branch of
-- `hilbertSumFunction` using `hilbertSumFunction_apply_of_finite`.
@[simp] theorem directSumFunction_coe_eq_hilbertSumFunction
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal)) (x : lp H 2) :
    (directSumFunction f x : EReal) =
      hilbertSumFunction (fun i xi ↦ (f i xi : EReal)) x := by
  rw [directSumFunction_apply, hilbertSumFunction_apply_of_finite]
  change _ = (@Finset.univ I (Fintype.ofFinite I)).sum _
  have huniv : (@Finset.univ I inferInstance) = (@Finset.univ I (Fintype.ofFinite I)) := by
    ext i
    simp
  exact congrArg (fun s : Finset I ↦ s.sum (fun i ↦ (f i (x i) : EReal))) huniv

/-- Properness of every coordinate function gives a nonempty effective
domain for the finite direct sum. -/
-- Proof sketch: choose one effective-domain point in each coordinate and package the resulting
-- family as an `lp H 2` element.
private theorem directSumFunction_effectiveDomain_nonempty_of_proper
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal))) :
    (effectiveDomain (directSumFunction f)).Nonempty := by
  classical
  let x₀ : ∀ i, H i := fun i ↦ Classical.choose (hproper i).effective_domain_nonempty
  have hx₀ : ∀ i, x₀ i ∈ effectiveDomain (f i) := by
    intro i
    exact Classical.choose_spec (hproper i).effective_domain_nonempty
  refine ⟨⟨x₀, Memℓp.all x₀⟩, ?_⟩
  exact (directSumFunction_mem_effectiveDomain_iff f _).mpr hx₀

/-- Along a coordinate slice through a family of effective-domain points, the finite direct sum
is the active coordinate value plus a constant real contribution from the fixed coordinates. -/
private theorem directSumFunction_coordinate_slice_apply
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal)) (x₀ : ∀ i, H i)
    (hx₀ : ∀ i, x₀ i ∈ effectiveDomain (f i)) (i : I) (z : H i) :
    (directSumFunction f (lp.coordinateSlice x₀ i z) : EReal) =
      (f i z : EReal) +
        ((∑ j ∈ @Finset.erase I (Classical.decEq I) Finset.univ i,
          (f j (x₀ j) : EReal).toReal : ℝ) : EReal) := by
  classical
  rw [directSumFunction_apply,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ (f j (lp.coordinateSlice x₀ i z j) : EReal)) (Finset.mem_univ i),
    lp.coordinateSlice_apply_self]
  apply congrArg ((f i z : EReal) + ·)
  calc
    ∑ j ∈ Finset.univ.erase i, (f j (lp.coordinateSlice x₀ i z j) : EReal) =
        ∑ j ∈ Finset.univ.erase i, (f j (x₀ j) : EReal) := by
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [lp.coordinateSlice_apply_of_ne _ (Finset.mem_erase.mp hj).1]
    _ = _ := EReal.finset_sum_eq_coe_sum_toReal _ _
      (fun j _ ↦ (mem_effectiveDomain_iff.mp (hx₀ j)).ne) (fun j _ ↦ (f j (x₀ j)).2.ne')

/-- A proper strictly convex `]-∞,+∞]`-valued function is Jensen convex on its
effective domain. -/
-- Proof sketch: properness supplies the required nonemptiness, and the weak Jensen inequality is
-- obtained from strict Jensen by splitting into the equal and distinct-point cases.
private theorem convexOn_effectiveDomain_of_strictlyConvex
    {K : Type*} [AddCommGroup K] [Module ℝ K]
    (g : K → Set.Ioi (⊥ : EReal))
    (hproper : IsProperExtendedRealFunction (fun x : K ↦ (g x : EReal))) (hg : StrictlyConvex g) :
    IsConvexOn g (effectiveDomain g) := by
  refine ⟨hproper.effective_domain_nonempty, ?_, ?_⟩
  · -- The chosen set is the effective domain itself.
    intro x hx
    exact hx
  · intro x hx y hy α hα0 hα1
    by_cases hxy : x = y
    · subst y
      have hcombo : α • x + (1 - α) • x = x := by
        calc
          α • x + (1 - α) • x = (α + (1 - α)) • x := by rw [add_smul]
          _ = x := by rw [add_comm α (1 - α), sub_add_cancel, one_smul]
      have hα_nonneg : 0 ≤ (α : EReal) := by
        exact EReal.coe_nonneg.mpr hα0.le
      have hβ_nonneg : 0 ≤ ((1 - α : ℝ) : EReal) := by
        exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
      have hsum : (α : EReal) + ((1 - α : ℝ) : EReal) = 1 := by
        rw [← EReal.coe_add, add_comm α (1 - α), sub_add_cancel, EReal.coe_one]
      have hweight :
          (α : EReal) * (g x : EReal) + ((1 - α : ℝ) : EReal) * (g x : EReal) = (g x : EReal) := by
        -- For equal points, the right-hand side collapses by distributivity and `α + (1 - α) = 1`.
        calc
          (α : EReal) * (g x : EReal) + ((1 - α : ℝ) : EReal) * (g x : EReal)
              = ((α : EReal) + ((1 - α : ℝ) : EReal)) * (g x : EReal) := by
                  symm
                  exact EReal.right_distrib_of_nonneg hα_nonneg hβ_nonneg
          _ = (g x : EReal) := by rw [hsum, one_mul]
      have hweight' : (α : EReal) * (g x : EReal) +
          (1 - (α : EReal)) * (g x : EReal) = (g x : EReal) := by
        simpa only [EReal.coe_sub, EReal.coe_one] using hweight
      rw [hcombo, hweight']
    · -- Distinct points satisfy the strict Jensen inequality, hence also the weak one.
      exact le_of_lt (hg.ineq hx hy hxy hα0 hα1)

section NormedSpace

variable [∀ i, NormedSpace ℝ (H i)]

/-- Coordinatewise convexity implies convexity of the finite direct sum on
its effective domain. -/
-- Proof sketch: apply each coordinate Jensen inequality to the corresponding coordinate of the
-- direct-sum convex combination, then sum the resulting inequalities over `Finset.univ`.
private theorem directSumFunction_convexOn_effectiveDomain_of_forall_convexOn
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal)))
    (hconv : ∀ i, IsConvexOn (f i) (effectiveDomain (f i))) :
    IsConvexOn (directSumFunction f) (effectiveDomain (directSumFunction f)) := by
  refine ⟨directSumFunction_effectiveDomain_nonempty_of_proper (f := f) hproper, ?_, ?_⟩
  · -- The chosen set is the effective domain itself.
    intro x hx
    exact hx
  · intro x hx y hy α hα0 hα1
    have hxcoord := (directSumFunction_mem_effectiveDomain_iff (f := f) (x := x)).1 hx
    have hycoord := (directSumFunction_mem_effectiveDomain_iff (f := f) (x := y)).1 hy
    let βE : EReal := ((1 - α : ℝ) : EReal)
    have hα_nonneg : 0 ≤ (α : EReal) := by
      exact EReal.coe_nonneg.mpr hα0.le
    have hβ_nonneg : 0 ≤ βE := by
      change 0 ≤ (((1 - α : ℝ) : EReal))
      exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
    have hα_ne_top : (α : EReal) ≠ ⊤ := by
      simp
    have hβ_ne_top : βE ≠ ⊤ := by
      have hβ_lt_top : βE < ⊤ := by
        simpa [βE] using (EReal.coe_lt_top (1 - α))
      exact ne_of_lt hβ_lt_top
    have hcoord :
        ∀ i,
          (f i ((α • x + (1 - α) • y) i) : EReal) ≤
            (α : EReal) * (f i (x i) : EReal) + βE * (f i (y i) : EReal) := by
      intro i
      -- Each coordinate satisfies Jensen's inequality on its own effective domain.
      simpa only [βE, EReal.coe_sub, EReal.coe_one, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply] using
        (hconv i).ineq (hxcoord i) (hycoord i) hα0 hα1
    -- Summing the coordinate inequalities yields the direct-sum inequality.
    calc
      (directSumFunction f (α • x + (1 - α) • y) : EReal)
          = ∑ i, (f i ((α • x + (1 - α) • y) i) : EReal) := by
              rw [directSumFunction_apply]
      _ ≤ ∑ i, ((α : EReal) * (f i (x i) : EReal) + βE * (f i (y i) : EReal)) := by
            exact Finset.sum_le_sum (fun i _ ↦ hcoord i)
      _ = ∑ i, (α : EReal) * (f i (x i) : EReal) + ∑ i, βE * (f i (y i) : EReal) := by
            rw [Finset.sum_add_distrib]
      _ = (α : EReal) * ∑ i, (f i (x i) : EReal) + βE * ∑ i, (f i (y i) : EReal) := by
            rw [← EReal.mul_finset_sum_of_nonneg_of_ne_top
                (a := (α : EReal)) hα_nonneg hα_ne_top (s := Finset.univ)
                (b := fun i ↦ (f i (x i) : EReal)),
              ← EReal.mul_finset_sum_of_nonneg_of_ne_top
                (a := βE) hβ_nonneg hβ_ne_top (s := Finset.univ)
                (b := fun i ↦ (f i (y i) : EReal))]
      _ = (α : EReal) * (directSumFunction f x : EReal) +
            βE * (directSumFunction f y : EReal) := by
            rw [directSumFunction_apply, directSumFunction_apply]

/-- If each coordinate function belongs to `Γ₀`, then their finite direct sum again belongs to
`Γ₀` on the finite `lp` sum of real normed spaces. -/
theorem directSumFunction_mem_gammaZero_of_forall_mem_gammaZero
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(H i)) :
    directSumFunction f ∈ Γ₀(lp H 2) := by
  rw [mem_gammaZero_iff]
  constructor
  · have hlsc : ∀ i, LowerSemicontinuous (fun x : H i ↦ (f i x : EReal)) := by
      intro i
      exact (mem_gammaZero_iff.mp (hf i)).1
    -- Lower semicontinuity is preserved by summing the coordinate functions over the finite index set.
    exact directSumFunction_lowerSemicontinuous (f := f) hlsc
  · have hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal)) := by
      intro i
      exact isProper_of_mem_gammaZero (hf i)
    have hconv : ∀ i, IsConvexOn (f i) (effectiveDomain (f i)) := by
      intro i
      exact (mem_gammaZero_iff.mp (hf i)).2
    exact directSumFunction_convexOn_effectiveDomain_of_forall_convexOn f hproper hconv

end NormedSpace

section Hilbert

variable [∀ i, InnerProductSpace ℝ (H i)]

/-- Convexity of the finite direct sum transfers to each coordinate
function by freezing the remaining coordinates at a proper base point. -/
-- Proof sketch: evaluate the global Jensen inequality on coordinate slices, rewrite each sliced
-- direct-sum value as `active coordinate + constant tail`, then cancel the common finite tail.
private theorem forall_convexOn_of_directSumFunction_convexOn
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal)))
    (hconv : IsConvexOn (directSumFunction f) (effectiveDomain (directSumFunction f))) :
    ∀ i, IsConvexOn (f i) (effectiveDomain (f i)) := by
  classical
  let x₀ : ∀ i, H i := fun i ↦ Classical.choose (hproper i).effective_domain_nonempty
  have hx₀ : ∀ i, x₀ i ∈ effectiveDomain (f i) := by
    intro i
    exact Classical.choose_spec (hproper i).effective_domain_nonempty
  intro i
  refine ⟨⟨x₀ i, hx₀ i⟩, ?_, ?_⟩
  · -- The target set is again the effective domain itself.
    intro x hx
    exact hx
  · intro x hx y hy α hα0 hα1
    let βE : EReal := ((1 - α : ℝ) : EReal)
    let c : ℝ := ∑ j ∈ Finset.univ.erase i, (f j (x₀ j) : EReal).toReal
    have hα_nonneg : 0 ≤ (α : EReal) := by
      exact EReal.coe_nonneg.mpr hα0.le
    have hβ_nonneg : 0 ≤ βE := by
      change 0 ≤ (((1 - α : ℝ) : EReal))
      exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
    have hα_ne_top : (α : EReal) ≠ ⊤ := by
      simp
    have hβ_ne_top : βE ≠ ⊤ := by
      have hβ_lt_top : βE < ⊤ := by
        simpa [βE] using (EReal.coe_lt_top (1 - α))
      exact ne_of_lt hβ_lt_top
    have hxs : lp.coordinateSlice x₀ i x ∈ effectiveDomain (directSumFunction f) := by
      rw [directSumFunction_mem_effectiveDomain_iff]
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [lp.coordinateSlice_apply_self] using hx
      · simpa only [lp.coordinateSlice_apply_of_ne _ hj] using hx₀ j
    have hys : lp.coordinateSlice x₀ i y ∈ effectiveDomain (directSumFunction f) := by
      rw [directSumFunction_mem_effectiveDomain_iff]
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [lp.coordinateSlice_apply_self] using hy
      · simpa only [lp.coordinateSlice_apply_of_ne _ hj] using hx₀ j
    have hslice :
        (f i (α • x + (1 - α) • y) : EReal) + (c : EReal) ≤
          (α : EReal) * ((f i x : EReal) + (c : EReal)) +
            βE * ((f i y : EReal) + (c : EReal)) := by
      have hglobal := hconv.ineq hxs hys hα0 hα1
      -- Rewrite the global inequality on slices into the active-coordinate plus frozen-tail form.
      rw [lp.coordinateSlice_convexCombination,
        directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
          (z := α • x + (1 - α) • y),
        directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
          (z := x),
        directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
          (z := y)] at hglobal
      exact hglobal
    have hrhs :
        (α : EReal) * ((f i x : EReal) + (c : EReal)) +
            βE * ((f i y : EReal) + (c : EReal)) =
          ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) + (c : EReal) := by
      have hsum : (α : EReal) + βE = 1 := by
        rw [show βE = ((1 - α : ℝ) : EReal) by rfl, ← EReal.coe_add]
        rw [add_comm α (1 - α), sub_add_cancel, EReal.coe_one]
      -- Expand both weighted slice values and collect the common tail contribution.
      calc
        (α : EReal) * ((f i x : EReal) + (c : EReal)) +
            βE * ((f i y : EReal) + (c : EReal))
            = (((α : EReal) * (f i x : EReal) + (α : EReal) * (c : EReal)) +
                (βE * (f i y : EReal) + βE * (c : EReal))) := by
                  rw [EReal.left_distrib_of_nonneg_of_ne_top hα_nonneg hα_ne_top,
                    EReal.left_distrib_of_nonneg_of_ne_top hβ_nonneg hβ_ne_top]
        _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) +
              ((α : EReal) * (c : EReal) + βE * (c : EReal)) := by
              simp only [add_assoc, add_left_comm]
        _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) +
              (((α : EReal) + βE) * (c : EReal)) := by
              rw [← EReal.right_distrib_of_nonneg hα_nonneg hβ_nonneg]
        _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) + (c : EReal) := by
              rw [hsum, one_mul]
    have hcancel :
        (f i (α • x + (1 - α) • y) : EReal) ≤
          (α : EReal) * (f i x : EReal) + βE * (f i y : EReal) := by
      -- Cancel the same finite tail from the two sliced Jensen expressions.
      rw [hrhs] at hslice
      exact (EReal.addLECancellable_coe c).add_le_add_iff_right.mp hslice
    exact hcancel

/-- Strict convexity of each coordinate function yields strict convexity
of the finite direct sum. -/
-- Proof sketch: choose one coordinate where two Hilbert-sum points differ, use the strict Jensen
-- inequality there and weak Jensen inequalities on the remaining coordinates, then sum them.
private theorem directSumFunction_strictlyConvex_of_forall_strictlyConvex
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal)))
    (hstrict : ∀ i, StrictlyConvex (f i)) :
    StrictlyConvex (directSumFunction f) := by
  intro x hx y hy hxy α hα0 hα1
  have hxcoord := (directSumFunction_mem_effectiveDomain_iff (f := f) (x := x)).1 hx
  have hycoord := (directSumFunction_mem_effectiveDomain_iff (f := f) (x := y)).1 hy
  classical
  have hcoord_ne : ∃ i, x i ≠ y i := by
    by_contra hnone
    apply hxy
    apply lp.ext
    funext j
    by_contra hj
    exact hnone ⟨j, hj⟩
  rcases hcoord_ne with ⟨i, hi⟩
  let βE : EReal := ((1 - α : ℝ) : EReal)
  have hα_nonneg : 0 ≤ (α : EReal) := by
    exact EReal.coe_nonneg.mpr hα0.le
  have hβ_nonneg : 0 ≤ βE := by
    change 0 ≤ (((1 - α : ℝ) : EReal))
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
  have hα_ne_top : (α : EReal) ≠ ⊤ := by
    simp
  have hβ_ne_top : βE ≠ ⊤ := by
    have hβ_lt_top : βE < ⊤ := by
      simpa [βE] using (EReal.coe_lt_top (1 - α))
    exact ne_of_lt hβ_lt_top
  have hcoord_le :
      ∀ j,
        (f j ((α • x + (1 - α) • y) j) : EReal) ≤
          (α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal) := by
    intro j
    -- The nondistinguished coordinates only require the weak Jensen inequality.
    simpa only [βE, EReal.coe_sub, EReal.coe_one, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply] using
      (convexOn_effectiveDomain_of_strictlyConvex (g := f j) (hproper := hproper j)
        (hg := hstrict j)).ineq (hxcoord j) (hycoord j) hα0 hα1
  have hcoord_lt :
      (f i ((α • x + (1 - α) • y) i) : EReal) <
        (α : EReal) * (f i (x i) : EReal) + βE * (f i (y i) : EReal) := by
    -- The distinguished coordinate contributes the strict Jensen inequality.
    simpa only [βE, EReal.coe_sub, EReal.coe_one, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply] using
      (hstrict i).ineq (hxcoord i) (hycoord i) hi hα0 hα1
  let L : I → ℝ := fun j ↦ (f j ((α • x + (1 - α) • y) j) : EReal).toReal
  let R : I → ℝ := fun j ↦
    α * (f j (x j) : EReal).toReal + (1 - α) * (f j (y j) : EReal).toReal
  have hright_eq : ∀ j,
      (α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal) = (R j : EReal) := by
    intro j
    have hfx_top : (f j (x j) : EReal) ≠ ⊤ := (mem_effectiveDomain_iff.mp (hxcoord j)).ne
    have hfy_top : (f j (y j) : EReal) ≠ ⊤ := (mem_effectiveDomain_iff.mp (hycoord j)).ne
    have hfx_bot : (f j (x j) : EReal) ≠ ⊥ := ne_of_gt (f j (x j)).2
    have hfy_bot : (f j (y j) : EReal) ≠ ⊥ := ne_of_gt (f j (y j)).2
    -- Each weighted coordinate upper bound is a genuine real cast.
    simp only [R, βE, EReal.coe_add, EReal.coe_mul, EReal.coe_toReal hfx_top hfx_bot,
      EReal.coe_toReal hfy_top hfy_bot]
  have hright_top : ∀ j,
      (α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal) < ⊤ := by
    intro j
    rw [hright_eq j]
    exact EReal.coe_lt_top (R j)
  have hleft_eq : ∀ j, (f j ((α • x + (1 - α) • y) j) : EReal) = (L j : EReal) := by
    intro j
    -- The left coordinate is finite because it is bounded above by a finite right-hand side.
    symm
    exact EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt (hcoord_le j) (hright_top j)))
      (ne_of_gt (f j ((α • x + (1 - α) • y) j)).2)
  have hcoord_le_real : ∀ j, L j ≤ R j := by
    intro j
    have hle := hcoord_le j
    rw [hleft_eq j, hright_eq j] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hcoord_lt_real : L i < R i := by
    have hlt := hcoord_lt
    rw [hleft_eq i, hright_eq i] at hlt
    exact EReal.coe_lt_coe_iff.mp hlt
  have hsum_lt :
      ∑ j, (f j ((α • x + (1 - α) • y) j) : EReal) <
        ∑ j, ((α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal)) := by
    have hreal_sum_lt : ∑ j, L j < ∑ j, R j := by
      -- Over the reals, one strict coordinate inequality and weak inequalities elsewhere sum strictly.
      exact Finset.sum_lt_sum (fun j _ ↦ hcoord_le_real j) ⟨i, Finset.mem_univ i, hcoord_lt_real⟩
    have hsum_left_eq :
        ∑ j, (f j ((α • x + (1 - α) • y) j) : EReal) = ((∑ j, L j : ℝ) : EReal) := by
      calc
        ∑ j, (f j ((α • x + (1 - α) • y) j) : EReal) = ∑ j, (L j : EReal) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hleft_eq j
        _ = ((∑ j, L j : ℝ) : EReal) := by
          simpa using (ereal_sum_coe Finset.univ L)
    have hsum_right_eq :
        ∑ j, ((α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal)) =
          ((∑ j, R j : ℝ) : EReal) := by
      calc
        ∑ j, ((α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal)) = ∑ j, (R j : EReal) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hright_eq j
        _ = ((∑ j, R j : ℝ) : EReal) := by
          simpa using (ereal_sum_coe Finset.univ R)
    rw [hsum_left_eq, hsum_right_eq]
    exact EReal.coe_lt_coe_iff.mpr hreal_sum_lt
  calc
    (directSumFunction f (α • x + (1 - α) • y) : EReal)
        = ∑ j, (f j ((α • x + (1 - α) • y) j) : EReal) := by
            rw [directSumFunction_apply]
    _ < ∑ j, ((α : EReal) * (f j (x j) : EReal) + βE * (f j (y j) : EReal)) := hsum_lt
    _ = ∑ j, (α : EReal) * (f j (x j) : EReal) + ∑ j, βE * (f j (y j) : EReal) := by
          rw [Finset.sum_add_distrib]
    _ = (α : EReal) * ∑ j, (f j (x j) : EReal) + βE * ∑ j, (f j (y j) : EReal) := by
          rw [← EReal.mul_finset_sum_of_nonneg_of_ne_top
              (a := (α : EReal)) hα_nonneg hα_ne_top (s := Finset.univ)
              (b := fun j ↦ (f j (x j) : EReal)),
            ← EReal.mul_finset_sum_of_nonneg_of_ne_top
              (a := βE) hβ_nonneg hβ_ne_top (s := Finset.univ)
              (b := fun j ↦ (f j (y j) : EReal))]
    _ = (α : EReal) * (directSumFunction f x : EReal) +
          βE * (directSumFunction f y : EReal) := by
          rw [directSumFunction_apply, directSumFunction_apply]

/-- Strict convexity of the finite direct sum transfers to each coordinate
function by restricting to coordinate slices. -/
-- Proof sketch: apply the global strict Jensen inequality to two slices through the same base
-- family, rewrite both direct-sum values as `active coordinate + constant tail`, and cancel.
private theorem forall_strictlyConvex_of_directSumFunction_strictlyConvex
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal)))
    (hstrict : StrictlyConvex (directSumFunction f)) :
    ∀ i, StrictlyConvex (f i) := by
  classical
  let x₀ : ∀ i, H i := fun i ↦ Classical.choose (hproper i).effective_domain_nonempty
  have hx₀ : ∀ i, x₀ i ∈ effectiveDomain (f i) := by
    intro i
    exact Classical.choose_spec (hproper i).effective_domain_nonempty
  intro i x hx y hy hxy α hα0 hα1
  let βE : EReal := ((1 - α : ℝ) : EReal)
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, (f j (x₀ j) : EReal).toReal
  have hα_nonneg : 0 ≤ (α : EReal) := by
    exact EReal.coe_nonneg.mpr hα0.le
  have hβ_nonneg : 0 ≤ βE := by
    change 0 ≤ (((1 - α : ℝ) : EReal))
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
  have hα_ne_top : (α : EReal) ≠ ⊤ := by
    simp
  have hβ_ne_top : βE ≠ ⊤ := by
    have hβ_lt_top : βE < ⊤ := by
      simpa [βE] using (EReal.coe_lt_top (1 - α))
    exact ne_of_lt hβ_lt_top
  have hxs : lp.coordinateSlice x₀ i x ∈ effectiveDomain (directSumFunction f) := by
    rw [directSumFunction_mem_effectiveDomain_iff]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [lp.coordinateSlice_apply_self] using hx
    · simpa only [lp.coordinateSlice_apply_of_ne _ hj] using hx₀ j
  have hys : lp.coordinateSlice x₀ i y ∈ effectiveDomain (directSumFunction f) := by
    rw [directSumFunction_mem_effectiveDomain_iff]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [lp.coordinateSlice_apply_self] using hy
    · simpa only [lp.coordinateSlice_apply_of_ne _ hj] using hx₀ j
  have hslice_ne : lp.coordinateSlice x₀ i x ≠ lp.coordinateSlice x₀ i y := by
    intro hxy_slice
    apply hxy
    have hcoord := congrArg (fun z : lp H 2 ↦ z i) hxy_slice
    simpa only [lp.coordinateSlice_apply_self] using hcoord
  have hslice :
      (f i (α • x + (1 - α) • y) : EReal) + (c : EReal) <
        (α : EReal) * ((f i x : EReal) + (c : EReal)) +
          βE * ((f i y : EReal) + (c : EReal)) := by
    have hglobal := hstrict.ineq hxs hys hslice_ne hα0 hα1
    -- Rewrite the global strict inequality on slices into the active-coordinate plus common-tail form.
    rw [lp.coordinateSlice_convexCombination,
      directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
        (z := α • x + (1 - α) • y),
      directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
        (z := x),
      directSumFunction_coordinate_slice_apply (f := f) (x₀ := x₀) hx₀ (i := i)
        (z := y)] at hglobal
    exact hglobal
  have hrhs :
      (α : EReal) * ((f i x : EReal) + (c : EReal)) +
          βE * ((f i y : EReal) + (c : EReal)) =
        ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) + (c : EReal) := by
    have hsum : (α : EReal) + βE = 1 := by
      rw [show βE = ((1 - α : ℝ) : EReal) by rfl, ← EReal.coe_add]
      rw [add_comm α (1 - α), sub_add_cancel, EReal.coe_one]
    -- Expand both weighted slice values and collect the common tail contribution.
    calc
      (α : EReal) * ((f i x : EReal) + (c : EReal)) +
          βE * ((f i y : EReal) + (c : EReal))
          = (((α : EReal) * (f i x : EReal) + (α : EReal) * (c : EReal)) +
              (βE * (f i y : EReal) + βE * (c : EReal))) := by
                rw [EReal.left_distrib_of_nonneg_of_ne_top hα_nonneg hα_ne_top,
                  EReal.left_distrib_of_nonneg_of_ne_top hβ_nonneg hβ_ne_top]
      _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) +
            ((α : EReal) * (c : EReal) + βE * (c : EReal)) := by
            simp only [add_assoc, add_left_comm]
      _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) +
            (((α : EReal) + βE) * (c : EReal)) := by
            rw [← EReal.right_distrib_of_nonneg hα_nonneg hβ_nonneg]
      _ = ((α : EReal) * (f i x : EReal) + βE * (f i y : EReal)) + (c : EReal) := by
            rw [hsum, one_mul]
  have hcancel :
      (f i (α • x + (1 - α) • y) : EReal) <
        (α : EReal) * (f i x : EReal) + βE * (f i y : EReal) := by
    -- Cancel the same finite tail from the strict slice inequality.
    rw [hrhs] at hslice
    rw [lt_iff_not_ge] at hslice ⊢
    exact fun h ↦ hslice ((EReal.addLECancellable_coe c).add_le_add_iff_right.mpr h)
  exact hcancel

/-- For a finite family of proper functions on real Hilbert spaces, the direct-sum function is
Jensen convex on its effective domain exactly when each coordinate function is Jensen convex on
its effective domain. It is strictly convex exactly when each coordinate function is strictly
convex. -/
-- Restrict Jensen inequalities to coordinate slices in one direction and sum coordinate
-- inequalities in the other.
theorem directSumFunction_convexOn_effectiveDomain_and_strictlyConvex_iff
    (f : ∀ i, H i → Set.Ioi (⊥ : EReal))
    (hproper : ∀ i, IsProperExtendedRealFunction (fun x : H i ↦ (f i x : EReal))) :
    (IsConvexOn (directSumFunction f) (effectiveDomain (directSumFunction f)) ↔
      ∀ i, IsConvexOn (f i) (effectiveDomain (f i))) ∧
    (StrictlyConvex (directSumFunction f) ↔ ∀ i, StrictlyConvex (f i)) := by
  constructor
  · constructor
    · intro hconv
      -- Freeze the other coordinates to read the global Jensen inequality on each coordinate slice.
      exact forall_convexOn_of_directSumFunction_convexOn (f := f) hproper hconv
    · intro hconv
      -- Sum the coordinatewise Jensen inequalities to recover convexity of the direct sum.
      exact directSumFunction_convexOn_effectiveDomain_of_forall_convexOn
        (f := f) hproper hconv
  · constructor
    · intro hstrict
      -- The strict Jensen inequality on the direct sum restricts to strict inequalities on slices.
      exact forall_strictlyConvex_of_directSumFunction_strictlyConvex
        (f := f) hproper hstrict
    · intro hstrict
      -- One strict coordinate inequality plus weak inequalities elsewhere gives strictness globally.
      exact directSumFunction_strictlyConvex_of_forall_strictlyConvex
        (f := f) hproper hstrict

end Hilbert

end ERealFunction
