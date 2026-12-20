/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Data.EReal.FamilySum
import ReasLib.Analysis.Convex.ConvexHull
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.Segment
import ReasLib.Data.EReal.Supremum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jensen convexity for extended-real-valued functions

This module defines Jensen convexity for functions with values in `EReal`
and defines `ERealFunction.gamma` by adjoining lower semicontinuity. It
gives a sequential liminf characterization and closure results for linear
precomposition, nonnegative scaling, pointwise suprema, and sums under
the appropriate sign and finiteness conditions.

On a real normed space, a member of this class that takes the value `⊥`
at any point is identically `⊥`. Jensen convexity also gives convex real
sublevel sets and equality of suprema over a set and its convex hull.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open Filter

universe u v

namespace ERealFunction

variable {H : Type u}

/-- Jensen convexity for an extended-real-valued function on a real module. -/
def IsConvex [AddCommMonoid H] [Module ℝ H] (f : H → EReal) : Prop :=
  ∀ ⦃x y : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
    f (a • x + (1 - a) • y) ≤ (a : EReal) * f x + (1 - a : EReal) * f y

/-- Jensen convexity on a real module is equivalent to the inequality for two
nonnegative weights whose sum is one. -/
theorem isConvex_iff_two_weights [AddCommMonoid H] [Module ℝ H] (f : H → EReal) :
    IsConvex f ↔ ∀ ⦃x y : H⦄ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
  constructor
  · intro hf x y a b ha hb hab
    have hb' : b = 1 - a := by linarith
    have ha₁ : a ≤ 1 := by linarith
    rw [hb']
    exact hf (x := x) (y := y) ha ha₁
  · intro hf x y a ha ha₁
    exact hf (x := x) (y := y) ha (sub_nonneg.mpr ha₁) (by ring)

/-- Precomposition with a real linear map preserves Jensen convexity of an
extended-real-valued function. -/
theorem IsConvex.comp_linearMap {K : Type v}
    [AddCommMonoid H] [Module ℝ H] [AddCommMonoid K] [Module ℝ K]
    {f : K → EReal} (hf : IsConvex f) (L : H →ₗ[ℝ] K) :
    IsConvex (f ∘ L) := by
  intro x y a ha0 ha1
  -- Linearity sends the convex combination to the one used in the Jensen inequality for `f`.
  simpa only [Function.comp_apply, map_add, map_smul] using
    hf (x := L x) (y := L y) (a := a) ha0 ha1

/-- If a Jensen-convex extended-real-valued function on a real normed space is `⊥` at `x`,
then it is `⊥` at every strict convex combination of `x` and any point `y`. -/
theorem IsConvex.strict_convex_combination_eq_bot [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → EReal} (hf : IsConvex f) {x y : H} (hx : f x = ⊥)
    {a : ℝ} (ha : 0 < a) (ha_lt_one : a < 1) :
    f (a • x + (1 - a) • y) = ⊥ := by
  apply le_bot_iff.mp
  calc
    f (a • x + (1 - a) • y)
        ≤ (a : EReal) * f x + (1 - a : EReal) * f y := hf ha.le ha_lt_one.le
    _ = ⊥ := by rw [hx, EReal.coe_mul_bot_of_pos ha, EReal.bot_add]

/-- The set of Jensen-convex, lower semicontinuous extended-real-valued functions on a
sequential topological real module. -/
def gamma (H : Type u) [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H] :
    Set (H → EReal) :=
  {f | IsConvex f ∧ LowerSemicontinuous f}

/-- Membership in `gamma H` means Jensen convexity and lower semicontinuity. -/
theorem mem_gamma_iff [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : H → EReal) :
    f ∈ gamma H ↔ IsConvex f ∧ LowerSemicontinuous f := by
  rfl

section

variable {K : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Precomposing a member of `gamma K` with a continuous linear map `L : H →L[ℝ] K`
gives a member of `gamma H`. -/
theorem mem_gamma_comp_continuousLinearMap
    (f : K → EReal) (L : H →L[ℝ] K) (hf : f ∈ gamma K) :
    f ∘ L ∈ gamma H := by
  rw [mem_gamma_iff] at hf ⊢
  -- Linearity preserves Jensen convexity, and continuity preserves lower semicontinuity.
  exact ⟨hf.1.comp_linearMap L.toLinearMap, hf.2.comp L.continuous⟩

/-- Precomposition of a proper extended-real-valued function `f` with a continuous linear map
`L` preserves properness when the effective domain of `f` meets the range of `L`. -/
theorem isProper_comp_continuousLinearMap
    (f : K → EReal) (L : H →L[ℝ] K) (hf_proper : IsProperExtendedRealFunction f)
    (hdom : (effective_domain f ∩ Set.range L).Nonempty) :
    IsProperExtendedRealFunction (f ∘ L) :=
  hf_proper.comp_of_nonempty_inter_range L hdom

/-- If a proper, Jensen-convex, lower semicontinuous function `f` on `K` has effective
domain meeting the range of a continuous linear map `L : H →L[ℝ] K`, then `f ∘ L`
is proper, Jensen-convex, and lower semicontinuous on `H`. -/
theorem isProper_and_mem_gamma_comp_continuousLinearMap
    (f : K → EReal) (L : H →L[ℝ] K) (hf_proper : IsProperExtendedRealFunction f)
    (hf_gamma : f ∈ gamma K) (hdom : (effective_domain f ∩ Set.range L).Nonempty) :
    IsProperExtendedRealFunction (f ∘ L) ∧ f ∘ L ∈ gamma H :=
  ⟨isProper_comp_continuousLinearMap f L hf_proper hdom,
    mem_gamma_comp_continuousLinearMap f L hf_gamma⟩

end

/-- Multiplying a member of `gamma H` by a nonnegative real scalar gives another member of
`gamma H`. -/
theorem const_mul_mem_gamma_of_nonneg
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : f ∈ gamma H) {a : ℝ} (ha : 0 ≤ a) :
    (fun x ↦ (a : EReal) * f x) ∈ gamma H := by
  rw [mem_gamma_iff] at hf ⊢
  rcases hf with ⟨hf_convex, hf_lsc⟩
  have haE : (0 : EReal) ≤ (a : EReal) := by exact_mod_cast ha
  refine ⟨?_, ?_⟩
  · intro x y b hb0 hb1
    calc
      (a : EReal) * f (b • x + (1 - b) • y) ≤
          (a : EReal) * ((b : EReal) * f x + (1 - b : EReal) * f y) :=
        (monotone_mul_left_of_nonneg haE) (hf_convex hb0 hb1)
      _ = (b : EReal) * ((a : EReal) * f x) + (1 - b : EReal) * ((a : EReal) * f y) := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top haE (EReal.coe_ne_top a)]
        congr 1 <;> ac_rfl
  · rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    calc
      (a : EReal) * f x ≤ (a : EReal) * liminf f (nhds x) :=
        (monotone_mul_left_of_nonneg haE) (hf_lsc.le_liminf x)
      _ = liminf (fun y ↦ (a : EReal) * f y) (nhds x) :=
        (EReal.liminf_const_mul_of_nonneg_of_ne_top haE (EReal.coe_ne_top a)).symm

/-- Membership in `gamma H` is equivalent to Jensen convexity and the liminf inequality
along every convergent sequence. -/
theorem mem_gamma_iff_seq_tendsto_le_liminf
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : H → EReal) :
    f ∈ gamma H ↔
      IsConvex f ∧
        ∀ ⦃x : H⦄ ⦃u : ℕ → H⦄,
          Tendsto u atTop (nhds x) → f x ≤ liminf (f ∘ u) atTop := by
  rw [mem_gamma_iff, _root_.lowerSemicontinuous_iff_seq_le_liminf]

section

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A Jensen-convex, lower semicontinuous extended-real-valued function on a real normed
space that takes the value `⊥` at one point is identically `⊥`. Lower semicontinuity
passes the constant `⊥` values along the strict convex combinations to the endpoint. -/
theorem eq_bot_of_mem_gamma_of_eq_bot {f : H → EReal} (hf : f ∈ gamma H) {x y : H}
    (hx : f x = ⊥) :
    f y = ⊥ := by
  rcases (mem_gamma_iff_seq_tendsto_le_liminf f).mp hf with ⟨hconv, hseq⟩
  let u : ℕ → H := fun n ↦ (1 / (n + 2 : ℝ)) • x + (1 - 1 / (n + 2 : ℝ)) • y
  have hu : Tendsto u atTop (nhds y) :=
    tendsto_reciprocal_convex_combination_to_right x y
  have hconst : (f ∘ u) = fun _ : ℕ ↦ (⊥ : EReal) := by
    funext n
    change f ((1 / (n + 2 : ℝ)) • x + (1 - 1 / (n + 2 : ℝ)) • y) = ⊥
    have hn : (1 : ℝ) < n + 2 := by
      exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)
    refine hconv.strict_convex_combination_eq_bot hx (one_div_pos.mpr (zero_lt_one.trans hn)) ?_
    simpa only [div_one] using one_div_lt_one_div_of_lt zero_lt_one hn
  have hliminf : f y ≤ liminf (f ∘ u) atTop := hseq hu
  rw [hconst, Filter.liminf_const] at hliminf
  exact le_bot_iff.mp hliminf

/-- If a Jensen-convex, lower semicontinuous extended-real-valued function on a real
normed space takes the value `⊥` at some point, every value is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_mem_gamma_of_eq_bot {f : H → EReal} (hf : f ∈ gamma H) {x : H}
    (hx : f x = ⊥) (y : H) :
    f y = ⊥ ∨ f y = ⊤ :=
  Or.inl (eq_bot_of_mem_gamma_of_eq_bot hf hx)

end

variable {I : Type*}

/-- The pointwise sum of two Jensen-convex extended-real-valued functions is Jensen-convex. -/
lemma IsConvex.add [AddCommMonoid H] [Module ℝ H] {g h : H → EReal} (hg : IsConvex g) (hh : IsConvex h) :
    IsConvex (fun x ↦ g x + h x) := by
  intro x y a ha0 ha1
  have haE_nonneg : (0 : EReal) ≤ (a : EReal) := by
    exact_mod_cast ha0
  have hbE_nonneg : (0 : EReal) ≤ (1 - a : EReal) := by
    exact_mod_cast sub_nonneg.mpr ha1
  have haE_ne_top : (a : EReal) ≠ ⊤ := EReal.coe_ne_top a
  have hbE_ne_top : (1 - a : EReal) ≠ ⊤ := EReal.coe_ne_top (1 - a)
  -- Add the two Jensen inequalities and then regroup the weighted terms.
  calc
    g (a • x + (1 - a) • y) + h (a • x + (1 - a) • y)
        ≤ ((a : EReal) * g x + (1 - a : EReal) * g y) +
            ((a : EReal) * h x + (1 - a : EReal) * h y) := by
          exact add_le_add (hg ha0 ha1) (hh ha0 ha1)
    _ = (a : EReal) * (g x + h x) + (1 - a : EReal) * (g y + h y) := by
          rw [EReal.left_distrib_of_nonneg_of_ne_top haE_nonneg haE_ne_top,
            EReal.left_distrib_of_nonneg_of_ne_top hbE_nonneg hbE_ne_top]
          ac_rfl

/-- The pointwise supremum of a family of Jensen-convex extended-real-valued functions is
Jensen-convex. -/
lemma IsConvex.iSup [AddCommMonoid H] [Module ℝ H] {J : Type*} (f : J → H → EReal)
    (hf : ∀ j, IsConvex (f j)) :
    IsConvex (fun x ↦ ⨆ j, f j x) := by
  intro x y a ha0 ha1
  have hpointwise :
      (⨆ j, f j (a • x + (1 - a) • y)) ≤
        ⨆ j, (a : EReal) * f j x + (1 - a : EReal) * f j y := by
    refine iSup_le fun j ↦ ?_
    exact (hf j ha0 ha1).trans
      (le_iSup (fun j ↦ (a : EReal) * f j x + (1 - a : EReal) * f j y) j)
  have hone_sub : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  -- Apply the weighted supremum estimate to match the Jensen bound for the supremum.
  calc
    (⨆ j, f j (a • x + (1 - a) • y))
        ≤ ⨆ j, (a : EReal) * f j x + (1 - a : EReal) * f j y := hpointwise
    _ ≤ (a : EReal) * (⨆ j, f j x) + (1 - a : EReal) * (⨆ j, f j y) :=
      EReal.iSup_weighted_add_le ha0 hone_sub

/-- Every finite pointwise partial sum of members of `gamma H` belongs to `gamma H`. -/
lemma finset_sum_mem_gamma
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : I → H → EReal) (s : Finset I) (hf : ∀ i, f i ∈ gamma H) :
    (fun x ↦ Finset.sum s (fun i ↦ f i x)) ∈ gamma H := by
  rw [mem_gamma_iff]
  refine ⟨?_, ?_⟩
  · classical
    -- Induct on the finite index set, using stability of Jensen convexity under pointwise
    -- addition.
    induction s using Finset.induction_on with
    | empty =>
        intro x y a ha0 ha1
        simp
    | @insert i s hi ih =>
        have hfi : IsConvex (f i) := (mem_gamma_iff (f i)).mp (hf i) |>.1
        -- The inductive partial sum is already convex, so add the new term on top.
        simpa [Finset.sum_insert, hi] using hfi.add ih
  · have hterm : ∀ i, LowerSemicontinuous (f i) := fun i ↦ (mem_gamma_iff (f i)).mp (hf i) |>.2
    -- Lower semicontinuity is preserved under finite pointwise sums.
    exact _root_.lowerSemicontinuous_finset_sum_ereal s f (fun i _ ↦ hterm i)

/-- The pointwise supremum of a family of members of `gamma H` is lower semicontinuous. -/
lemma lowerSemicontinuous_iSup_of_gamma
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    {J : Type*} (f : J → H → EReal)
    (hf : ∀ j, f j ∈ gamma H) :
    LowerSemicontinuous (fun x ↦ ⨆ j, f j x) := by
  -- Extract lower semicontinuity from each `gamma` hypothesis and pass to the supremum.
  refine lowerSemicontinuous_iSup fun j ↦ ?_
  exact (mem_gamma_iff (f j)).mp (hf j) |>.2

/-- The pointwise supremum of any family of Jensen-convex, lower semicontinuous
extended-real-valued functions on a sequential topological space with an additive
commutative group and real module structure is again Jensen-convex and lower semicontinuous. -/
theorem iSup_mem_gamma
    [TopologicalSpace H] [SequentialSpace H] [AddCommGroup H] [Module ℝ H]
    (f : I → H → EReal) (hf : ∀ i, f i ∈ gamma H) :
    (fun x ↦ ⨆ i, f i x) ∈ gamma H := by
  rw [mem_gamma_iff]
  exact ⟨IsConvex.iSup f (fun i ↦ ((mem_gamma_iff (f i)).mp (hf i)).1),
    lowerSemicontinuous_iSup_of_gamma f hf⟩

/-- The pointwise family sum of members of `gamma H` belongs to `gamma H` if the index type
is finite and no summand takes the value `⊥`, or if every summand is pointwise nonnegative. -/
theorem familySum_mem_gamma
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : I → H → EReal) (hf : ∀ i, f i ∈ gamma H)
    (hcases : (Finite I ∧ ∀ i x, f i x ≠ ⊥) ∨ ∀ i x, (0 : EReal) ≤ f i x) :
    familySum f ∈ gamma H := by
  classical
  by_cases hI : Finite I
  · -- In the finite branch, `familySum` is the ordinary finite sum over `I`.
    rw [@familySum_of_finite H I f hI]
    exact finset_sum_mem_gamma f (@Finset.univ I (@Fintype.ofFinite I hI)) hf
  · -- In the infinite branch, rewrite `familySum` as the supremum of its finite partial sums.
    rw [familySum_eq_iSup_nonemptyFinitePartialSums f hI, mem_gamma_iff]
    refine ⟨?_, ?_⟩
    · -- Each nonempty finite partial sum is convex, so their pointwise supremum is convex.
      exact IsConvex.iSup (J := {s : Finset I // s.Nonempty})
        (fun J x ↦ Finset.sum (J : Finset I) (fun i ↦ f i x))
        (fun J ↦ (mem_gamma_iff _).mp (finset_sum_mem_gamma f (J : Finset I) hf) |>.1)
    · -- Each nonempty finite partial sum is lower semicontinuous, so their supremum is too.
      exact lowerSemicontinuous_iSup_of_gamma (J := {s : Finset I // s.Nonempty})
        (fun J x ↦ Finset.sum (J : Finset I) (fun i ↦ f i x))
        (fun J ↦ finset_sum_mem_gamma f (J : Finset I) hf)

/-- The lower level sets of a Jensen-convex extended-real-valued function are convex. -/
private theorem convex_le_of_isConvex [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : IsConvex f) (r : EReal) :
    Convex ℝ {x : H | f x ≤ r} := by
  refine EReal.rec ?_ ?_ ?_ r
  · refine (convex_iff_forall_pos).2 ?_
    intro x hx y hy a b ha hb hab
    have ha_one : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    have hcomb :
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
      simpa [hb_eq, EReal.coe_sub, EReal.coe_one] using hf (x := x) (y := y) ha.le ha_one
    have hx_bot : f x = ⊥ := le_bot_iff.mp hx
    have hy_bot : f y = ⊥ := le_bot_iff.mp hy
    have haE : 0 < (a : EReal) := EReal.coe_pos.mpr ha
    have hbE : 0 < (b : EReal) := EReal.coe_pos.mpr hb
    simpa [hx_bot, hy_bot, EReal.mul_bot_of_pos haE, EReal.mul_bot_of_pos hbE] using hcomb
  · intro ξ
    have hconv_epi : Convex ℝ (realEpigraph f) := by
      refine (convex_epigraph_iff_jensen_on_dom f).2 ?_
      intro x y _ _ a ha ha_lt_one
      rw [EReal.coe_sub, EReal.coe_one]
      exact hf ha.le ha_lt_one.le
    change Convex ℝ (realSublevelSet f ξ)
    exact convex_lowerLevelSet_of_convex_epigraph f hconv_epi ξ
  · simpa using (convex_univ : Convex ℝ (Set.univ : Set H))

/-- Every real sublevel set of a Jensen-convex extended-real-valued function is convex. -/
theorem IsConvex.convex_realSublevelSet [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : IsConvex f) (α : ℝ) : Convex ℝ (realSublevelSet f α) :=
  convex_le_of_isConvex hf α

/-- A Jensen-convex extended-real-valued function has the same supremum on a set and on
its convex hull. -/
theorem sSup_image_convexHull_eq_of_isConvex [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : IsConvex f) (C : Set H) :
    sSup (f '' convexHull ℝ C) = sSup (f '' C) := by
  have hquasi : QuasiconvexOn ℝ Set.univ f :=
    convex_univ.quasiconvexOn_of_convex_le (convex_le_of_isConvex hf)
  exact hquasi.sSup_image_convexHull (Set.subset_univ C)

end ERealFunction
