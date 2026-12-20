/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.Sublinear
public import ReasLib.Analysis.Convex.PositiveCone
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.Function
public import ReasLib.Data.EReal.SMul
import Mathlib.Data.EReal.Inv
import all ReasLib.Analysis.Convex.PositiveHomogeneous

/-!
# Positive homogeneity and conic epigraphs

An extended-real-valued function is positively homogeneous exactly when its
real-height epigraph is closed under positive scaling. This scaling property
also passes to the effective domain. For a positively homogeneous function,
subadditivity, sublinearity, and convexity of the epigraph are equivalent.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, second edition (2017), Chapter 10.
-/

public section

open scoped Pointwise

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

private lemma mem_realEpigraph_smul_iff_of_isPositiveCone {f : H → EReal}
    (h_epi : Set.IsPositiveCone (realEpigraph f)) {a : ℝ} (ha : 0 < a) {x : H} {r : ℝ} :
    (a • x, a • r) ∈ realEpigraph f ↔ (x, r) ∈ realEpigraph f := by
  constructor
  · intro h
    have h' : a⁻¹ • (a • x, a • r) ∈ realEpigraph f :=
      h_epi.smul_subset (inv_pos.mpr ha) (Set.smul_mem_smul_set h)
    simpa only [Prod.smul_mk, inv_smul_smul₀ ha.ne'] using h'
  · intro h
    have h' : a • (x, r) ∈ realEpigraph f :=
      h_epi.smul_subset ha (Set.smul_mem_smul_set h)
    simpa only [Prod.smul_mk] using h'

-- Positive homogeneity transports the epigraph inequality under positive dilation.
-- Conversely, inverse dilation identifies the two scaled functions' epigraphs at every
-- real height, which determines their values even at either infinity.
/-- An extended-real-valued function on a real vector space is positively homogeneous if and only
if its real-height epigraph is a strictly positive cone. -/
theorem positivelyHomogeneous_iff_isPositiveCone_realEpigraph (f : H → EReal) :
    PositivelyHomogeneous f ↔ Set.IsPositiveCone (realEpigraph f) := by
  constructor
  · intro hf
    rw [Set.isPositiveCone_iff_eq_pos_smul]
    apply Set.Subset.antisymm
    · intro p hp
      exact Set.mem_smul.mpr ⟨1, by simp, p, hp, by simp⟩
    · rintro _ ⟨a, ha, ⟨x, r⟩, hp, rfl⟩
      change 0 < a at ha
      change a • (x, r) ∈ realEpigraph f
      rw [Prod.smul_mk, mem_realEpigraph, hf.map_smul_of_pos ha x, EReal.real_smul_def,
        smul_eq_mul, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (mem_realEpigraph.mp hp) (EReal.coe_nonneg.mpr ha.le)
  · intro h_epi x a ha
    have hEq : realEpigraph (fun y ↦ f (a • y)) = realEpigraph (fun y ↦ a • f y) := by
      ext ⟨y, r⟩
      have hr : a • (r / a) = r := by
        rw [smul_eq_mul, mul_comm a, div_mul_cancel₀ _ ha.ne']
      calc
        (y, r) ∈ realEpigraph (fun z ↦ f (a • z)) ↔
            (a • y, a • (r / a)) ∈ realEpigraph f := by
          rw [hr, mem_realEpigraph, mem_realEpigraph]
        _ ↔ (y, r / a) ∈ realEpigraph f :=
          mem_realEpigraph_smul_iff_of_isPositiveCone h_epi ha
        _ ↔ (y, r) ∈ realEpigraph (fun z ↦ a • f z) := by
          rw [mem_realEpigraph, mem_realEpigraph, EReal.coe_div]
          rw [EReal.real_smul_def, mul_comm (a : EReal)]
          exact EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)
    exact le_antisymm (realEpigraph_subset_realEpigraph_iff.mp hEq.symm.subset x)
      (realEpigraph_subset_realEpigraph_iff.mp hEq.subset x)

-- Lift a point of the effective domain to a real epigraph point, dilate that point,
-- and project back to the first coordinate.
/-- The effective domain of an extended-real-valued function is a strictly positive cone
when its real-height epigraph is a strictly positive cone. -/
theorem isPositiveCone_effective_domain_of_isPositiveCone_realEpigraph {f : H → EReal}
    (h_epi : Set.IsPositiveCone (realEpigraph f)) : Set.IsPositiveCone (effective_domain f) := by
  rw [Set.isPositiveCone_iff_eq_pos_smul]
  apply Set.Subset.antisymm
  · intro x hx
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · rintro _ ⟨a, ha, x, hx, rfl⟩
    obtain ⟨r, hr⟩ := exists_mem_realEpigraph_of_mem_effective_domain hx
    have hscaled : a • (x, r) ∈ realEpigraph f :=
      h_epi.smul_subset ha (Set.smul_mem_smul_set hr)
    exact mem_effective_domain_of_mem_realEpigraph (by simpa only [Prod.smul_mk] using hscaled)

omit [Module ℝ H] in
private theorem add_subset_epigraph_of_subadditive {f : H → EReal} (hf : Subadditive f) :
    realEpigraph f + realEpigraph f ⊆ realEpigraph f := by
  rintro _ ⟨⟨x, ξ⟩, hx, ⟨y, η⟩, hy, rfl⟩
  have hxd := mem_effective_domain_of_mem_realEpigraph hx
  have hyd := mem_effective_domain_of_mem_realEpigraph hy
  rw [mem_realEpigraph] at hx hy ⊢
  change f (x + y) ≤ ((ξ + η : ℝ) : EReal)
  rw [EReal.coe_add]
  exact (hf.map_add_le hxd hyd).trans (add_le_add hx hy)

omit [Module ℝ H] in
private theorem value_eq_bot_of_add_subset_epigraph {f : H → EReal}
    (hf : realEpigraph f + realEpigraph f ⊆ realEpigraph f)
    {x y : H} (hx : f x = ⊥) (hy : y ∈ effective_domain f) :
    f (x + y) = ⊥ := by
  obtain ⟨η, hy_epi⟩ := exists_mem_realEpigraph_of_mem_effective_domain hy
  refine (EReal.eq_bot_iff_forall_lt _).2 ?_
  intro r
  let ξ : ℝ := r - η - 1
  have hx_epi : (x, ξ) ∈ realEpigraph f := by
    rw [mem_realEpigraph, hx]
    simp [ξ]
  have hxy_epi : (x + y, ξ + η) ∈ realEpigraph f := by
    exact hf <| Set.mem_add.2 ⟨(x, ξ), hx_epi, (y, η), hy_epi, by simp [ξ]⟩
  rw [mem_realEpigraph] at hxy_epi
  have hlt : ((ξ + η : ℝ) : EReal) < (r : EReal) := by
    rw [show ξ + η = r - 1 by
      dsimp [ξ]
      ring]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ zero_lt_one)
  exact lt_of_le_of_lt hxy_epi hlt

omit [Module ℝ H] in
private theorem subadditive_of_add_subset_epigraph {f : H → EReal}
    (hf : realEpigraph f + realEpigraph f ⊆ realEpigraph f) :
    Subadditive f := by
  intro x y hx hy
  by_cases hfx : f x = ⊥
  · have hxy_bot : f (x + y) = ⊥ :=
      value_eq_bot_of_add_subset_epigraph hf hfx hy
    simp [hxy_bot, hfx]
  · by_cases hfy : f y = ⊥
    · have hyx_bot : f (y + x) = ⊥ :=
        value_eq_bot_of_add_subset_epigraph hf hfy hx
      have hxy_bot : f (x + y) = ⊥ := by
        simpa [add_comm] using hyx_bot
      simp [hxy_bot, hfy]
    · have hxtop : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
      have hytop : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
      have hx_epi : (x, (f x).toReal) ∈ realEpigraph f := by
        simp [mem_realEpigraph, EReal.coe_toReal hxtop hfx]
      have hy_epi : (y, (f y).toReal) ∈ realEpigraph f := by
        simp [mem_realEpigraph, EReal.coe_toReal hytop hfy]
      have hxy_epi : (x + y, (f x).toReal + (f y).toReal) ∈ realEpigraph f := by
        exact hf <| Set.mem_add.2 ⟨(x, (f x).toReal), hx_epi, (y, (f y).toReal), hy_epi, by simp⟩
      rw [mem_realEpigraph] at hxy_epi
      calc
        f (x + y) ≤ (((f x).toReal + (f y).toReal : ℝ) : EReal) := hxy_epi
        _ = f x + f y := by
          rw [EReal.coe_add, EReal.coe_toReal hxtop hfx, EReal.coe_toReal hytop hfy]

private theorem convex_iff_add_subset_of_isPositiveCone {C : Set H} (hC_cone : Set.IsPositiveCone C) :
    Convex ℝ C ↔ C + C ⊆ C := by
  constructor
  · intro hC_convex z hz
    rcases Set.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
    have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ C := by
      exact (convex_iff_add_mem.1 hC_convex) hx hy (by positivity) (by positivity) (by norm_num)
    have hsum : (2 : ℝ) • (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∈ C := by
      exact hC_cone.smul_subset (by positivity) (Set.smul_mem_smul_set hmid)
    simpa [smul_add, smul_smul] using hsum
  · intro hAdd
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    by_cases ha_zero : a = 0
    · subst ha_zero
      have hb_one : b = 1 := by linarith
      subst hb_one
      simpa using hy
    by_cases hb_zero : b = 0
    · subst hb_zero
      have ha_one : a = 1 := by linarith
      subst ha_one
      simpa using hx
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_zero)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_zero)
    exact hAdd <| Set.add_mem_add
      (hC_cone.smul_subset ha_pos (Set.smul_mem_smul_set hx))
      (hC_cone.smul_subset hb_pos (Set.smul_mem_smul_set hy))

/-- A positively homogeneous extended-real-valued function is subadditive if and only if its
real-height epigraph is convex. -/
theorem subadditive_iff_convex_epigraph_of_positivelyHomogeneous (f : H → EReal)
    (hf : PositivelyHomogeneous f) :
    Subadditive f ↔ Convex ℝ (realEpigraph f) := by
  have hcone := (positivelyHomogeneous_iff_isPositiveCone_realEpigraph f).1 hf
  rw [convex_iff_add_subset_of_isPositiveCone hcone]
  exact ⟨add_subset_epigraph_of_subadditive, subadditive_of_add_subset_epigraph⟩

/-- Under a fixed positive-homogeneity hypothesis, a `]-∞,+∞]`-valued function is subadditive if
and only if it is Jensen convex. -/
theorem subadditive_iff_isConvex_of_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal))
    (hf : PositivelyHomogeneous fun x : H ↦ (f x : EReal)) :
    Subadditive (fun x : H ↦ (f x : EReal)) ↔ IsConvex (fun x : H ↦ (f x : EReal)) := by
  rw [subadditive_iff_convex_epigraph_of_positivelyHomogeneous
    (fun x : H ↦ (f x : EReal)) hf]
  exact ⟨isConvex_of_convex_epigraph f, convex_epigraph_of_isConvex f⟩

/-- A positively homogeneous extended-real-valued function is sublinear if and only if its
real-height epigraph is convex. -/
theorem sublinear_iff_convex_epigraph_of_positivelyHomogeneous (f : H → EReal)
    (hf : PositivelyHomogeneous f) :
    Sublinear f ↔ Convex ℝ (realEpigraph f) := by
  rw [Sublinear]
  constructor
  · intro hsublinear
    exact (subadditive_iff_convex_epigraph_of_positivelyHomogeneous f
      hsublinear.1).1 hsublinear.2
  · intro hconv
    exact ⟨hf, (subadditive_iff_convex_epigraph_of_positivelyHomogeneous f hf).2 hconv⟩

/-- A positively homogeneous `]-∞,+∞]`-valued function on a real vector space
is sublinear if and only if it is Jensen convex. -/
theorem sublinear_iff_isConvex_of_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal))
    (hf : PositivelyHomogeneous fun x : H ↦ (f x : EReal)) :
    Sublinear (fun x : H ↦ (f x : EReal)) ↔ IsConvex (fun x : H ↦ (f x : EReal)) := by
  rw [sublinear_iff_convex_epigraph_of_positivelyHomogeneous
    (fun x : H ↦ (f x : EReal)) hf]
  exact ⟨isConvex_of_convex_epigraph f, convex_epigraph_of_isConvex f⟩

end ERealFunction
