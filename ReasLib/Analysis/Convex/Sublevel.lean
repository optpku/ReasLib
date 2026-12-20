/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import ReasLib.Analysis.Convex.Continuous
import ReasLib.Analysis.Convex.Topology
import ReasLib.Data.EReal.Operations
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Sublevel sets of convex functions

Strict and weak sublevel sets of convex extended-real functions are convex.
The weak sublevel at an extended-real threshold is an intersection of strict
sublevels at larger real thresholds, and a real sublevel is empty below the
infimum of the function.

For a Jensen-convex function taking values above bottom, a nonempty strict
sublevel equals the interior of the corresponding weak sublevel when the
function is upper semicontinuous at every point of the strict sublevel. The
module also gives conditions for that semicontinuity on an open effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 4 and Section 7.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 8.
-/

public section

open scoped BigOperators

/-- Strict real sublevel sets of a convex function are convex. -/
lemma convex_sublevel_lt_real_of_convexFunction {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) (r : Real) :
    Convex ℝ {x | f x < (r : EReal)} := by
  classical
  have hf' : ConvexFunctionOn (Set.univ) f := by
    simpa [ConvexFunction] using hf
  have hstrict := (convexFunctionOn_univ_iff_strict_inequality (f := f)).1 hf'
  intro x hx y hy a b ha hb hab
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith [hab, hb0]
    simpa [hb0, ha1] using hx
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith [hab, ha0]
    simpa [ha0, hb1] using hy
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_lt1 : b < 1 := by linarith [hab, ha_pos]
  have ha_eq : a = 1 - b := by linarith [hab]
  have hlt :
      f ((1 - b) • x + b • y) <
        ((1 - b : Real) : EReal) * (r : EReal) + ((b : Real) : EReal) * (r : EReal) :=
    hstrict x y r r b hx hy hb_pos hb_lt1
  have hcalc_real : (1 - b) * r + b * r = r := by ring
  have hcalc :
      ((1 - b : Real) : EReal) * (r : EReal) + ((b : Real) : EReal) * (r : EReal)
        = (r : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hcalc_real]
  have hcomb : a • x + b • y = (1 - b) • x + b • y := by
    simp [ha_eq]
  have hlt' :
      f (a • x + b • y) <
        ((1 - b : Real) : EReal) * (r : EReal) + ((b : Real) : EReal) * (r : EReal) := by
    simpa [hcomb] using hlt
  exact (lt_of_lt_of_eq hlt' hcalc)

/-- The strict sublevel at `⊤` is the effective domain, hence convex. -/
lemma convex_sublevel_lt_top_of_convexFunction {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) :
    Convex ℝ {x | f x < (⊤ : EReal)} := by
  have hf' : ConvexFunctionOn (Set.univ) f := by
    simpa [ConvexFunction] using hf
  have hconv : Convex ℝ (effectiveDomain Set.univ f) :=
    effectiveDomain_convex (S := Set.univ) (f := f) hf'
  simpa [effectiveDomain_eq] using hconv

/-- A non-strict sublevel is the intersection of strict real sublevels above it. -/
lemma sublevel_le_eq_iInter_lt_real {X : Type*} {f : X → EReal} (α : EReal) :
    {x | f x ≤ α} =
      ⋂ (β : {β : Real // (α : EReal) < β}), {x | f x < (β : EReal)} := by
  ext x; constructor
  · intro hx
    refine Set.mem_iInter.2 ?_
    intro β
    exact lt_of_le_of_lt hx β.property
  · intro hx
    have hx' :
        ∀ β : {β : Real // (α : EReal) < β}, f x < (β : EReal) := by
      intro β
      have hxβ : x ∈ {x | f x < (β : EReal)} := (Set.mem_iInter.1 hx) β
      simpa using hxβ
    by_contra hnot
    have hlt : α < f x := lt_of_not_ge hnot
    obtain ⟨β, hαβ, hβfx⟩ := EReal.exists_between_coe_real hlt
    have hfx : f x < (β : EReal) := hx' ⟨β, hαβ⟩
    exact (lt_asymm hβfx hfx)

/-- For any convex function `f` and any `α ∈ [-∞, +∞]`, the level sets
`{x | f x < α}` and `{x | f x ≤ α}` are convex. -/
theorem convexFunction_level_sets_convex {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) (α : EReal) :
    Convex ℝ {x | f x < α} ∧ Convex ℝ {x | f x ≤ α} := by
  classical
  have hstrict : Convex ℝ {x | f x < α} := by
    cases α using EReal.rec with
    | bot =>
        have hset : {x | f x < (⊥ : EReal)} = (∅ : Set (Fin n → Real)) := by
          ext x; simp
        simpa [hset] using (convex_empty : Convex ℝ (∅ : Set (Fin n → Real)))
    | coe r =>
        simpa using (convex_sublevel_lt_real_of_convexFunction (f := f) hf r)
    | top =>
        simpa using (convex_sublevel_lt_top_of_convexFunction (f := f) hf)
  have hle : Convex ℝ {x | f x ≤ α} := by
    have hconv :
        ∀ β : {β : Real // (α : EReal) < β}, Convex ℝ {x | f x < (β : EReal)} := by
      intro β
      simpa using (convex_sublevel_lt_real_of_convexFunction (f := f) hf (β : Real))
    simpa [sublevel_le_eq_iInter_lt_real (f := f) (α := α)] using (convex_iInter hconv)
  exact ⟨hstrict, hle⟩

/-- Let `f_i` be a convex function on `ℝ^n` and `α_i` be a real number for each
`i ∈ I`. Then `C = {x | f_i(x) ≤ α_i, ∀ i ∈ I}` is a convex set. -/
lemma convex_iInter_sublevel_sets {n : Nat} {I : Type*}
    (f : I → (Fin n → Real) → EReal) (α : I → Real) (hf : ∀ i, ConvexFunction (f i)) :
    Convex ℝ {x | ∀ i, f i x ≤ (α i : EReal)} := by
  have hconv : ∀ i, Convex ℝ {x | f i x ≤ (α i : EReal)} := by
    intro i
    exact (convexFunction_level_sets_convex (f := f i) (α := (α i : EReal)) (hf i)).2
  simpa [Set.ofPred_forall] using (convex_iInter hconv)

/-- A convex extended-real function has convex strict and weak sublevels. Simultaneous
real sublevel constraints for a family of convex functions define a convex set. When the
first function avoids `⊥`, it also satisfies Jensen’s inequality for nonnegative weights
summing to one. -/
lemma convexity_inequality_analysis {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) (hnotbot : ∀ x, f x ≠ ⊥) (β : EReal) {I : Type*}
    (g : I → (Fin n → Real) → EReal) (α : I → Real) (hg : ∀ i, ConvexFunction (g i)) :
    (Convex ℝ {x | f x < β} ∧ Convex ℝ {x | f x ≤ β}) ∧
      Convex ℝ {x | ∀ i, g i x ≤ (α i : EReal)} ∧
      (∀ m : Nat, ∀ w : Fin m → Real, ∀ x : Fin m → (Fin n → Real),
        (∀ i, 0 ≤ w i) → (Finset.univ.sum (fun i => w i) = 1) →
          f (Finset.univ.sum (fun i => w i • x i)) ≤
            Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i))) := by
  refine ⟨convexFunction_level_sets_convex (f := f) hf β, ?_⟩
  refine ⟨convex_iInter_sublevel_sets (f := g) (α := α) hg, ?_⟩
  have hf' : ConvexFunctionOn Set.univ f := by
    simpa [ConvexFunction] using hf
  simpa using (jensen_inequality_of_convexFunctionOn_univ (f := f) hf' hnotbot)

namespace ERealFunction

/-- The weak sublevel set at a real threshold strictly below the infimum is empty. -/
theorem realSublevelSet_eq_empty_of_lt_iInf {X : Type*} (f : X → EReal) {α : ℝ}
    (hα : (α : EReal) < iInf f) : realSublevelSet f α = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (not_le_of_gt (hα.trans_le (iInf_le f x))) (mem_realSublevelSet.mp hx)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- If a function with values above bottom is Jensen convex on its effective domain and has a
point strictly below a real threshold, the interior of the weak sublevel lies in the strict
sublevel. -/
theorem IsConvexOn.interior_realSublevelSet_subset_strictRealSublevelSet
    {f : H → Set.Ioi (⊥ : EReal)} {r : ℝ} {x₀ : H}
    (hconv : IsConvexOn f (effectiveDomain f)) (hx₀ : (f x₀ : EReal) < (r : EReal)) :
    interior (realSublevelSet f.asEReal r) ⊆ strictRealSublevelSet f.asEReal r := by
  intro x hx
  apply mem_strictRealSublevelSet.mpr
  by_cases hxx₀ : x = x₀
  · simpa only [hxx₀] using hx₀
  · obtain ⟨y, α, hy, hα0, hα1, hx_eq⟩ :=
      exists_strict_convexCombination_of_mem_interior hx hxx₀
    have hdom : realSublevelSet f.asEReal r ⊆ effectiveDomain f :=
      preimage_Iic_subset_effective_domain (EReal.coe_ne_top r)
    have hx₀_dom : x₀ ∈ effectiveDomain f := hdom (mem_realSublevelSet.mpr hx₀.le)
    have hy_le : (f y : EReal) ≤ (r : EReal) := mem_realSublevelSet.mp hy
    -- Extrapolation provides the second endpoint for Jensen's inequality.
    rw [hx_eq]
    exact (hconv.ineq (hdom hy) hx₀_dom hα0 hα1).trans_lt
      (EReal.convexCombination_lt_coe hα0 hα1 hy_le hx₀)

/-- For a function with values above bottom that is Jensen convex on its effective domain,
a nonempty strict real sublevel equals the interior of the corresponding weak sublevel if
the function is ambiently upper semicontinuous at every point of the strict sublevel. -/
theorem IsConvexOn.strictRealSublevelSet_eq_interior
    {f : H → Set.Ioi (⊥ : EReal)} {r : ℝ}
    (hconv : IsConvexOn f (effectiveDomain f))
    (hne : (strictRealSublevelSet f.asEReal r).Nonempty)
    (husc : ∀ x ∈ strictRealSublevelSet f.asEReal r, UpperSemicontinuousAt f.asEReal x) :
    strictRealSublevelSet f.asEReal r = interior (realSublevelSet f.asEReal r) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (husc x hx).mem_interior_realSublevelSet (mem_strictRealSublevelSet.mp hx)
  · obtain ⟨x₀, hx₀⟩ := hne
    exact hconv.interior_realSublevelSet_subset_strictRealSublevelSet
      (x₀ := x₀) (mem_strictRealSublevelSet.mp hx₀)

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A function with values above bottom that is Jensen convex on its open effective domain
is ambiently upper semicontinuous at every point of a strict real sublevel if the function
is lower semicontinuous or the complete real inner product space is finite-dimensional. -/
theorem IsConvexOn.upperSemicontinuousAt_on_strictRealSublevelSet
    {f : E → Set.Ioi (⊥ : EReal)} {r : ℝ}
    (hconv : IsConvexOn f (effectiveDomain f))
    (hopen : IsOpen (effectiveDomain f))
    (hreg : LowerSemicontinuous f.asEReal ∨ FiniteDimensional ℝ E) :
    ∀ x ∈ strictRealSublevelSet f.asEReal r, UpperSemicontinuousAt f.asEReal x := by
  intro x hx
  have hx_dom : x ∈ effectiveDomain f :=
    mem_effectiveDomain_iff.mpr ((mem_strictRealSublevelSet.mp hx).trans (EReal.coe_lt_top r))
  have hx_cont :
      x ∈ {y : E | ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball y ρ ⊆ effectiveDomain f ∧
        ContinuousAt (fun z ↦ (f z : EReal).toReal) y} := by
    rw [hconv.continuityPoints_toReal_eq_interior_effectiveDomain (Or.inr hreg),
      hopen.interior_eq]
    exact hx_dom
  obtain ⟨ρ, hρ, hball, hcont⟩ := hx_cont
  exact (continuousAt_asEReal_of_continuousAt_toReal f hopen hx_dom hcont).upperSemicontinuousAt

/-- A nonempty strict real sublevel of a function with values above bottom that is Jensen
convex on its effective domain is open if the function is ambiently upper semicontinuous
at every point of that sublevel, or if the effective domain is open and either the function
is lower semicontinuous or the complete real inner product space is finite-dimensional. -/
theorem IsConvexOn.isOpen_strictRealSublevelSet
    {f : E → Set.Ioi (⊥ : EReal)} {r : ℝ}
    (hconv : IsConvexOn f (effectiveDomain f))
    (hne : (strictRealSublevelSet f.asEReal r).Nonempty)
    (h :
      (∀ x ∈ strictRealSublevelSet f.asEReal r, UpperSemicontinuousAt f.asEReal x) ∨
      (IsOpen (effectiveDomain f) ∧ (LowerSemicontinuous f.asEReal ∨ FiniteDimensional ℝ E))) :
    IsOpen (strictRealSublevelSet f.asEReal r) := by
  rcases h with husc | ⟨hopen, hreg⟩
  · rw [hconv.strictRealSublevelSet_eq_interior hne husc]
    exact isOpen_interior
  · rw [hconv.strictRealSublevelSet_eq_interior hne
      (hconv.upperSemicontinuousAt_on_strictRealSublevelSet hopen hreg)]
    exact isOpen_interior

end

end ERealFunction
