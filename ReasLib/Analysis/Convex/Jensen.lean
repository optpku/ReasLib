/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.EReal
public import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Data.EReal.FiniteSum

/-!
# Jensen convexity for extended-real functions

This module defines Jensen convexity and strict Jensen convexity for
functions with values in `(-∞, +∞]`. It relates convexity to the real-height
epigraph, gives convexity of the effective domain, and relates the
extended-real inequalities to convexity of the real restriction.

Strict convexity is equivalent to finite Jensen's inequality for points
of the effective domain and weights in `(0, 1)` summing to one, with
equality exactly when all the indexed points coincide.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 8 and 10.
-/

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- A function with values strictly above bottom is Jensen convex on a nonempty subset of
its effective domain when it satisfies Jensen's inequality for coefficients strictly between
zero and one. No convexity assumption on the subset is imposed. -/
def IsConvexOn (f : H → Set.Ioi (⊥ : EReal)) (C : Set H) : Prop :=
  C.Nonempty ∧ C ⊆ effectiveDomain f ∧
    ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
      (f (α • x + (1 - α) • y) : EReal) ≤
        (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal)

/-- A set on which a function is Jensen convex is nonempty. -/
theorem IsConvexOn.nonempty {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : IsConvexOn f C) : C.Nonempty :=
  hf.1

/-- A set on which a function is Jensen convex is contained in its effective domain. -/
theorem IsConvexOn.subset_effective_domain {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : IsConvexOn f C) : C ⊆ effective_domain (fun x ↦ (f x : EReal)) :=
  hf.2.1

/-- Jensen convexity bounds the value at a strict convex combination of two points of the set. -/
theorem IsConvexOn.ineq {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : IsConvexOn f C) {x y : H} (hx : x ∈ C) (hy : y ∈ C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (f (α • x + (1 - α) • y) : EReal) ≤
      (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) :=
  hf.2.2 hx hy hα0 hα1

/-- Jensen convexity on the effective domain implies convexity of the real-height epigraph. -/
theorem IsConvexOn.convex_realEpigraph {f : H → Set.Ioi (⊥ : EReal)}
    (hf : IsConvexOn f (effective_domain (fun x ↦ (f x : EReal)))) :
    Convex ℝ (realEpigraph (fun x ↦ (f x : EReal))) := by
  refine (convex_epigraph_iff_jensen_on_dom (fun x ↦ (f x : EReal))).2 ?_
  intro x y hx hy α hα hα_lt_one
  have hcoef : (1 - (α : EReal)) = ((1 - α : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    norm_num
  simpa only [hcoef] using hf.ineq hx hy hα hα_lt_one

/-- Jensen convexity on the entire effective domain makes the effective domain convex. -/
theorem IsConvexOn.convex_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)}
    (hf : IsConvexOn f (effectiveDomain f)) : Convex ℝ (effectiveDomain f) := by
  have hconv : is_convex_function f.asEReal := hf.convex_realEpigraph
  exact effective_domain_convex_of_is_convex_function hconv

/-- For a function valued in `]-∞,+∞]`, Jensen convexity on the entire effective domain
implies convexity in the sense of `ConvexOn` of the finite real representative on that domain. -/
theorem IsConvexOn.toReal_convexOn_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)}
    (hf : IsConvexOn f (effectiveDomain f)) :
    _root_.ConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x : EReal).toReal) := by
  have hconv : is_convex_function f.asEReal := hf.convex_realEpigraph
  exact convexOn_toReal_of_is_convex_function hconv (fun x _ ↦ (f x).property.ne')

/-- A `]-∞,+∞]`-valued function is strictly convex if the strict Jensen inequality holds
for distinct points in its effective domain and every coefficient in `(0,1)`. The effective
domain may be empty. -/
def StrictlyConvex (f : H → Set.Ioi (⊥ : EReal)) : Prop :=
  ∀ ⦃x : H⦄, x ∈ effectiveDomain f → ∀ ⦃y : H⦄, y ∈ effectiveDomain f → x ≠ y →
    ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
      (f (α • x + (1 - α) • y) : EReal) <
        (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal)

/-- A `]-∞,+∞]`-valued function is strictly convex on a nonempty subset of its effective
domain if the strict Jensen inequality holds for distinct points in the subset and every
coefficient in `(0,1)`. The inequality is evaluated in the ambient space. -/
def StrictlyConvexOn (f : H → Set.Ioi (⊥ : EReal)) (C : Set H) : Prop :=
  C.Nonempty ∧ C ⊆ effectiveDomain f ∧
    ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → x ≠ y → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
      (f (α • x + (1 - α) • y) : EReal) <
        (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal)

/-- A strictly convex function satisfies the strict Jensen inequality at any two distinct
effective-domain points. -/
theorem StrictlyConvex.ineq {f : H → Set.Ioi (⊥ : EReal)} (hf : StrictlyConvex f)
    {x y : H} (hx : x ∈ effectiveDomain f) (hy : y ∈ effectiveDomain f) (hxy : x ≠ y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (f (α • x + (1 - α) • y) : EReal) <
      (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) :=
  hf hx hy hxy hα0 hα1

/-- A proper strictly convex function with values in `]-∞,+∞]` satisfies the weak Jensen
inequality on its nonempty effective domain. -/
theorem isConvexOn_effectiveDomain_of_proper_strictlyConvex
    {g : H → Set.Ioi (⊥ : EReal)}
    (hproper : IsProperExtendedRealFunction (fun x : H ↦ (g x : EReal)))
    (hg : StrictlyConvex g) :
    IsConvexOn g (effectiveDomain g) := by
  refine ⟨hproper.effective_domain_nonempty, subset_rfl, ?_⟩
  intro x hx y hy α hα0 hα1
  by_cases hxy : x = y
  · subst y
    have hsum : α + (1 - α) = 1 := by
      rw [add_comm α (1 - α), sub_add_cancel]
    have hcombo : α • x + (1 - α) • x = x := by
      rw [← add_smul, hsum, one_smul]
    have hcoef : ((1 - α : ℝ) : EReal) = 1 - (α : EReal) := by
      rw [EReal.coe_sub, EReal.coe_one]
    have hα : 0 ≤ (α : EReal) := EReal.coe_nonneg.mpr hα0.le
    have hβ : 0 ≤ ((1 - α : ℝ) : EReal) := EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1.le)
    rw [hcombo, ← hcoef, ← EReal.right_distrib_of_nonneg hα hβ,
      ← EReal.coe_add, hsum, EReal.coe_one, one_mul]
  · exact le_of_lt (hg.ineq hx hy hxy hα0 hα1)

/-- A strictly convex function is strictly convex on each nonempty subset of its effective
domain. -/
theorem StrictlyConvex.strictlyConvexOn {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : StrictlyConvex f) (hC_nonempty : C.Nonempty) (hC_dom : C ⊆ effectiveDomain f) :
    StrictlyConvexOn f C := by
  refine ⟨hC_nonempty, hC_dom, ?_⟩
  intro x hx y hy hxy α hα0 hα1
  exact hf.ineq (hC_dom hx) (hC_dom hy) hxy hα0 hα1

/-- A set on which a function is strictly Jensen convex is nonempty. -/
theorem StrictlyConvexOn.nonempty {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : StrictlyConvexOn f C) : C.Nonempty :=
  hf.1

/-- A set on which a function is strictly Jensen convex is contained in its effective domain. -/
theorem StrictlyConvexOn.subset_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : StrictlyConvexOn f C) : C ⊆ effectiveDomain f :=
  hf.2.1

/-- A function strictly convex on `C` satisfies the strict Jensen inequality for distinct points
of `C`. -/
theorem StrictlyConvexOn.ineq {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hf : StrictlyConvexOn f C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (f (α • x + (1 - α) • y) : EReal) <
      (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) :=
  hf.2.2 hx hy hxy hα0 hα1

/-- For `]-∞,+∞]`-valued functions, Jensen convexity on the closed segment implies convexity of
the real-height epigraph. -/
theorem convex_epigraph_of_isConvex (f : H → Set.Ioi (⊥ : EReal))
    (hf : IsConvex fun x : H ↦ (f x : EReal)) :
    Convex ℝ (realEpigraph fun x : H ↦ (f x : EReal)) := by
  refine (convex_epigraph_iff_jensen_on_dom (fun x : H ↦ (f x : EReal))).2 ?_
  intro x y _ _ a ha ha_lt_one
  have hcoef : (1 - (a : EReal)) = ((1 - a : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    norm_num
  simpa only [hcoef] using hf ha.le ha_lt_one.le

/-- For `]-∞,+∞]`-valued functions, convexity of the real-height epigraph implies Jensen
convexity on the closed segment. -/
theorem isConvex_of_convex_epigraph (f : H → Set.Ioi (⊥ : EReal))
    (hf : Convex ℝ (realEpigraph fun x : H ↦ (f x : EReal))) :
    IsConvex fun x : H ↦ (f x : EReal) := by
  intro x y a ha0 ha1
  have hcoef_eq : (1 - (a : EReal)) = ((1 - a : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    norm_num
  change (f (a • x + (1 - a) • y) : EReal) ≤
    (a : EReal) * (f x : EReal) + (1 - (a : EReal)) * (f y : EReal)
  by_cases ha_zero : a = 0
  · subst ha_zero
    simp
  by_cases ha_one : a = 1
  · subst ha_one
    rw [hcoef_eq]
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
  have ha_lt_one : a < 1 := lt_of_le_of_ne ha1 ha_one
  by_cases hx : x ∈ effective_domain (fun z : H ↦ (f z : EReal))
  · by_cases hy : y ∈ effective_domain (fun z : H ↦ (f z : EReal))
    · exact (convex_epigraph_iff_jensen_on_dom (fun z : H ↦ (f z : EReal))).1
        hf hx hy ha_pos ha_lt_one |>.trans_eq (by rw [hcoef_eq])
    · have hy_top : (f y : EReal) =
        ⊤ := not_mem_effective_domain_iff.mp hy
      have hx_term_ne_bot : (a : EReal) * (f x : EReal) ≠ ⊥ := by
        rw [EReal.mul_ne_bot]
        refine ⟨Or.inl (EReal.coe_ne_bot a), Or.inr (f x).property.ne',
          Or.inl (EReal.coe_ne_top a), Or.inl (EReal.coe_nonneg.mpr ha0)⟩
      rw [hcoef_eq, hy_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr (sub_pos.mpr ha_lt_one))]
      exact by
        simp [EReal.add_top_of_ne_bot hx_term_ne_bot]
  · have hx_top : (f x : EReal) =
      ⊤ := not_mem_effective_domain_iff.mp hx
    have hy_term_ne_bot : (((1 - a : ℝ) : EReal) * (f y : EReal)) ≠ ⊥ := by
      rw [EReal.mul_ne_bot]
      refine ⟨Or.inl (EReal.coe_ne_bot (1 - a)), Or.inr (f y).property.ne',
        Or.inl (EReal.coe_ne_top (1 - a)),
        Or.inl (EReal.coe_nonneg.mpr (sub_nonneg.mpr ha1))⟩
    have hrhs_top :
        (a : EReal) * (f x : EReal) + (1 - (a : EReal)) * (f y : EReal) = ⊤ := by
      rw [hx_top, hcoef_eq, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha_pos)]
      exact EReal.top_add_of_ne_bot hy_term_ne_bot
    exact by
      simp [hrhs_top]

open scoped BigOperators

universe v

omit [AddCommGroup H] [Module ℝ H] in
/-- At an effective-domain point, the extended-real weighted value is the coercion of
the real weight times the real representative of the function value. -/
private lemma weighted_value_term_eq_coe_toReal (f : H → Set.Ioi (⊥ : EReal))
    {x : H} (hx : x ∈ effectiveDomain f) (a : ℝ) :
    (a : EReal) * (f x : EReal) = ((a * (f x : EReal).toReal : ℝ) : EReal) := by
  have htop := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hfinite := EReal.coe_toReal htop (f x).property.ne'
  rw [EReal.coe_mul, hfinite]

/-- The effective domain of a strictly convex extended-real-valued function is convex. -/
theorem StrictlyConvex.convex_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)}
    (hf : StrictlyConvex f) : Convex ℝ (effectiveDomain f) := by
  refine convex_iff_pairwise_pos.mpr ?_
  intro x hx y hy hxy a b ha hb hab
  rw [mem_effectiveDomain_iff]
  have hineq := hf.ineq hx hy hxy ha (show a < 1 by linarith)
  have hb_eq : 1 - a = b := by linarith
  rw [← EReal.coe_one, ← EReal.coe_sub, hb_eq] at hineq
  calc
    (f (a • x + b • y) : EReal) <
        (a : EReal) * (f x : EReal) + (b : EReal) * (f y : EReal) := hineq
    _ = ((a * (f x : EReal).toReal + b * (f y : EReal).toReal : ℝ) : EReal) := by
      rw [weighted_value_term_eq_coe_toReal f hx, weighted_value_term_eq_coe_toReal f hy,
        EReal.coe_add]
    _ < ⊤ := EReal.coe_lt_top _

/-- A strictly convex `]-∞,+∞]`-valued function has a strictly convex real representative
on its effective domain. -/
theorem StrictlyConvex.toReal_strictConvexOn_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : StrictlyConvex f) :
    _root_.StrictConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x : EReal).toReal) := by
  have hconv := hf.convex_effectiveDomain
  refine ⟨hconv, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hmem : a • x + b • y ∈ effectiveDomain f := hconv hx hy ha.le hb.le hab
  have htop := ne_of_lt ((mem_effectiveDomain_iff).mp hmem)
  have hfinite := EReal.coe_toReal htop (f (a • x + b • y)).property.ne'
  have hineq := hf.ineq hx hy hxy ha (show a < 1 by linarith)
  have hb_eq : 1 - a = b := by linarith
  rw [← EReal.coe_one, ← EReal.coe_sub, hb_eq] at hineq
  rw [weighted_value_term_eq_coe_toReal f hx, weighted_value_term_eq_coe_toReal f hy,
    ← EReal.coe_add, ← hfinite] at hineq
  exact EReal.coe_lt_coe_iff.mp hineq

omit [AddCommGroup H] [Module ℝ H] in
/-- The sum of extended-real weighted values at effective-domain points is the coercion
of the corresponding real weighted sum of the real representatives. -/
private lemma weighted_value_sum_eq_coe_sum_toReal (f : H → Set.Ioi (⊥ : EReal))
    {I : Type v} (s : Finset I) (α : I → ℝ) (x : I → H)
    (hdom : ∀ i ∈ s, x i ∈ effectiveDomain f) :
    (∑ i ∈ s, (α i : EReal) * (f (x i) : EReal)) =
      ((∑ i ∈ s, α i * (f (x i) : EReal).toReal : ℝ) : EReal) := by
  calc
    (∑ i ∈ s, (α i : EReal) * (f (x i) : EReal)) =
        ∑ i ∈ s, ((α i * (f (x i) : EReal).toReal : ℝ) : EReal) :=
      Finset.sum_congr rfl (fun i hi ↦ weighted_value_term_eq_coe_toReal f (hdom i hi) (α i))
    _ = _ := ereal_sum_coe s _

/-- For weights summing to one, a family is constant on the indexing finset if and only if
each of its points there equals the barycenter. -/
private lemma exists_constant_iff_eq_barycenter {I : Type v} (s : Finset I) (α : I → ℝ) (x : I → H)
    (hsum : ∑ i ∈ s, α i = 1) :
    (∃ y, ∀ i ∈ s, x i = y) ↔ ∀ i ∈ s, x i = ∑ i ∈ s, α i • x i := by
  let barycenter := ∑ i ∈ s, α i • x i
  constructor
  · intro hconst i hi
    rcases hconst with ⟨y, hy⟩
    have hbary : barycenter = y := by
      -- A constant weighted family collapses to the common value because the weights sum to `1`.
      calc
        barycenter = ∑ j ∈ s, α j • y := by
          simp only [barycenter]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp [hy j hj]
        _ = (∑ j ∈ s, α j) • y := by
          symm
          exact Finset.sum_smul
        _ = y := by
          simp [hsum]
    change x i = barycenter
    rw [hbary]
    exact hy i hi
  · intro hbary
    exact ⟨barycenter, hbary⟩

/-- A `]-∞,+∞]`-valued function is strictly convex if and only if finite Jensen's inequality
holds for families in its effective domain with real weights in `(0,1)` summing to one,
with equality exactly when the family is constant on the indexing finset. -/
theorem strictlyConvex_iff_finset_jensen
    (f : H → Set.Ioi (⊥ : EReal)) :
    StrictlyConvex f ↔
      ∀ {I : Type v} (s : Finset I) (α : I → ℝ) (x : I → H),
        (∀ i ∈ s, α i ∈ Set.Ioo (0 : ℝ) 1) →
        (∑ i ∈ s, α i = 1) →
        (∀ i ∈ s, x i ∈ effectiveDomain f) →
          (f (∑ i ∈ s, α i • x i) : EReal) ≤
              ∑ i ∈ s, (α i : EReal) * (f (x i) : EReal) ∧
            ((f (∑ i ∈ s, α i • x i) : EReal) =
                ∑ i ∈ s, (α i : EReal) * (f (x i) : EReal) ↔
              ∃ y, ∀ i ∈ s, x i = y) := by
  constructor
  · intro hf I s α x hα hsum hdom
    let barycenter : H := ∑ i ∈ s, α i • x i
    let g : H → ℝ := fun z ↦ (f z : EReal).toReal
    have hg : _root_.StrictConvexOn ℝ (effectiveDomain f) g :=
      hf.toReal_strictConvexOn_effectiveDomain
    have hα_nonneg : ∀ i ∈ s, 0 ≤ α i := fun i hi ↦ (hα i hi).1.le
    -- Convexity of the effective domain keeps the barycenter in the domain.
    have hbary_dom : barycenter ∈ effectiveDomain f := hg.1.sum_mem hα_nonneg hsum hdom
    have hbary_eq : (g barycenter : EReal) = (f barycenter : EReal) :=
      EReal.coe_toReal (ne_of_lt ((mem_effectiveDomain_iff).mp hbary_dom))
        (f barycenter).property.ne'
    have hvalue_sum :
        (∑ i ∈ s, (α i : EReal) * (f (x i) : EReal)) =
          ((∑ i ∈ s, α i * g (x i) : ℝ) : EReal) :=
      weighted_value_sum_eq_coe_sum_toReal f s α x hdom
    have hreal_le : g barycenter ≤ ∑ i ∈ s, α i * g (x i) :=
      hg.convexOn.map_sum_le hα_nonneg hsum hdom
    have hreal_eq :
        g barycenter = ∑ i ∈ s, α i * g (x i) ↔ ∀ i ∈ s, x i = barycenter :=
      hg.map_sum_eq_iff (fun i hi ↦ (hα i hi).1) hsum hdom
    -- Both sides are finite, so the real Jensen inequality and its equality case transfer.
    change (f barycenter : EReal) ≤ _ ∧ ((f barycenter : EReal) = _ ↔ _)
    rw [← hbary_eq, hvalue_sum]
    exact ⟨EReal.coe_le_coe hreal_le,
      EReal.coe_eq_coe_iff.trans
        (hreal_eq.trans (exists_constant_iff_eq_barycenter s α x hsum).symm)⟩
  · intro hstrict x hx y hy hxy α hα hα_lt_one
    let s2 : Finset (ULift.{v, 0} (Fin 2)) := {⟨0⟩, ⟨1⟩}
    let β : ULift.{v, 0} (Fin 2) → ℝ := fun i ↦ ![α, 1 - α] i.down
    let p : ULift.{v, 0} (Fin 2) → H := fun i ↦ ![x, y] i.down
    have h01 : (⟨0⟩ : ULift.{v, 0} (Fin 2)) ≠ ⟨1⟩ := by
      intro h
      have hdown := congrArg ULift.down h
      exact (by decide : (0 : Fin 2) ≠ 1) hdown
    have hβ_mem : ∀ i ∈ s2, β i ∈ Set.Ioo (0 : ℝ) 1 := by
      intro i _
      rcases i with ⟨i⟩
      fin_cases i
      · exact ⟨hα, hα_lt_one⟩
      · simpa [β] using
          (show 1 - α ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    have hβ_sum : ∑ i ∈ s2, β i = 1 := by
      simp [s2, Finset.sum_pair h01, β]
    have hp_dom : ∀ i ∈ s2, p i ∈ effectiveDomain f := by
      intro i _
      rcases i with ⟨i⟩
      fin_cases i
      · simpa [p] using hx
      · simpa [p] using hy
    have hfamily := hstrict s2 β p hβ_mem hβ_sum hp_dom
    have hpair :
        (f (α • x + (1 - α) • y) : EReal) ≤
            (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) ∧
          ((f (α • x + (1 - α) • y) : EReal) =
              (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) ↔
            ∃ z, ∀ i ∈ s2, p i = z) := by
      simpa only [s2, Finset.sum_pair h01, β, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        EReal.coe_sub, EReal.coe_one] using hfamily
    -- Equality in the two-point family would identify the distinct endpoints.
    refine lt_of_le_of_ne hpair.1 ?_
    intro heq
    obtain ⟨z, hz⟩ := hpair.2.mp heq
    have hxz : x = z := hz ⟨0⟩ (by simp [s2])
    have hyz : y = z := hz ⟨1⟩ (by simp [s2])
    exact hxy (hxz.trans hyz.symm)

/-- The everywhere-finite extended-real lift of a strictly convex real function on `ℝ`
is strictly convex. -/
theorem strictlyConvex_toERealIoi_of_strictConvexOn_univ
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) :
    StrictlyConvex f.toERealIoi := by
  intro x _ y _ hxy a ha0 ha1
  have hb0 : 0 < 1 - a := sub_pos.mpr ha1
  have hab : a + (1 - a) = 1 := by ring
  have hineq : f (a • x + (1 - a) • y) < a * f x + (1 - a) * f y :=
    hf.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha0 hb0 hab
  have hineqE := EReal.coe_lt_coe_iff.mpr hineq
  simpa only [Function.toERealIoi_apply, EReal.coe_add, EReal.coe_mul, EReal.coe_sub,
    EReal.coe_one] using hineqE

end ERealFunction
