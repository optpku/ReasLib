/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Constructions
public import ReasLib.Data.EReal.Function
public import ReasLib.Data.EReal.Operations
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective and finite domains of extended-real functions

The effective domain consists of points with value below positive
infinity and is the projection of the epigraph with real heights. The
finite domain restricts this set to real values. For functions that avoid
negative infinity, the effective domain of a sum is the intersection of
the summands' effective domains. Finite domains obey the analogous
intersection formula for pointwise sums, and composition pulls domains
back along the argument map.

For a bifunction, the domain records the inputs whose slices have
nonempty effective domain. The module also gives sequential criteria for
continuity on a domain and shows that short rays from interior points
stay in the domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapters 1, 8, and 9.
* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 2, 3, and 5.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

universe u v

section

variable {E : Type u}

/-- The effective domain of an extended real-valued function is the set of points where its
value is strictly below `+∞`. -/
def effective_domain (f : E → EReal) : Set E := {x | f x < ⊤}

/-- A point belongs to the effective domain exactly when the function value is strictly less than
`∞`. -/
@[simp] lemma mem_effective_domain {f : E → EReal} {x : E} :
    x ∈ effective_domain f ↔ f x < ⊤ :=
  Iff.rfl

namespace ERealFunction

/-- The effective domain of a `]-∞,+∞]`-valued function consists of its finite-valued points. -/
def effectiveDomain (f : E → Set.Ioi (⊥ : EReal)) : Set E :=
  {x | (f x : EReal) < ⊤}

/-- A point belongs to the effective domain exactly when its value is below positive infinity. -/
theorem mem_effectiveDomain_iff {f : E → Set.Ioi (⊥ : EReal)} {x : E} :
    x ∈ effectiveDomain f ↔ (f x : EReal) < ⊤ :=
  mem_effective_domain

/-- If the value of `f` at zero is zero, then zero belongs to its effective domain. -/
lemma zero_mem_effectiveDomain_of_zero_value
    {H : Type u} [NormedAddCommGroup H] (f : H → Set.Ioi (⊥ : EReal)) (hzero : (f 0 : EReal) = 0) :
    0 ∈ effectiveDomain f := by
  -- Rewriting the value at the origin shows directly that it is finite.
  rw [mem_effectiveDomain_iff, hzero]
  simp

end ERealFunction

/-- The lift of a real-valued function to `]-∞,+∞]` has full effective domain. -/
@[simp] theorem Function.effectiveDomain_toEReal (f : E → ℝ) :
    ERealFunction.effectiveDomain f.toERealIoi = Set.univ := by
  ext x
  rw [ERealFunction.mem_effectiveDomain_iff, Function.toERealIoi_apply]
  simp only [Set.mem_univ, iff_true]
  exact EReal.coe_lt_top (f x)

/-- A point is in the effective domain of `f ∘ g` exactly when its image under `g` is
in the effective domain of `f`. -/
theorem mem_effective_domain_comp_iff {H : Type u} {K : Type v}
    (f : K → EReal) (g : H → K) (x : H) :
    x ∈ effective_domain (f ∘ g) ↔ g x ∈ effective_domain f :=
  Iff.rfl

/-- Effective-domain membership is equivalent to avoiding positive infinity. -/
@[simp] theorem mem_effective_domain_iff_ne_top {f : E → EReal} {x : E} :
    x ∈ effective_domain f ↔ f x ≠ ⊤ := by
  rw [mem_effective_domain, lt_top_iff_ne_top]

namespace ERealFunction

/-- The effective domain of a bifunction consists of the inputs whose slices have
nonempty effective domain. -/
def bifunctionDomain {U X : Type*} (F : U → X → EReal) : Set U :=
  {u | (effective_domain (F u)).Nonempty}

/-- An input belongs to the bifunction domain exactly when its slice attains a value
different from positive infinity. -/
@[simp] theorem mem_bifunctionDomain {U X : Type*} {F : U → X → EReal} {u : U} :
    u ∈ bifunctionDomain F ↔ ∃ x, F u x ≠ ⊤ := by
  change (∃ x, x ∈ effective_domain (F u)) ↔ _
  simp only [mem_effective_domain_iff_ne_top]

end ERealFunction

/-- A point lies outside the effective domain exactly when the value is positive infinity. -/
@[simp] theorem not_mem_effective_domain_iff {f : E → EReal} {x : E} :
    x ∉ effective_domain f ↔ f x = ⊤ := by
  rw [mem_effective_domain_iff_ne_top]
  simp

/-- Any `Iic a` sublevel set with `a ≠ ⊤` is contained in the effective domain. -/
theorem preimage_Iic_subset_effective_domain {f : E → EReal} {a : EReal} (ha : a ≠ ⊤) :
    f ⁻¹' Set.Iic a ⊆ effective_domain f := by
  intro x hx
  rw [mem_effective_domain]
  exact lt_of_le_of_lt hx (lt_top_iff_ne_top.mpr ha)

-- Proof sketch: for `α > 0`, multiplication by `(α : EReal)` is order-preserving and sends `⊤`
-- to `⊤`, so `((α : EReal) * f x) < ⊤` holds exactly when `f x < ⊤`. Extensionality on points
-- then gives equality of the two effective domains.
/-- Multiplication by a positive real scalar preserves the effective domain of an
extended-real-valued function on an arbitrary type. -/
theorem effective_domain_pos_real_mul {E : Type u} (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    effective_domain (fun x ↦ (α : EReal) * f x) = effective_domain f := by
  have hαE_pos : (0 : EReal) < (α : EReal) := by
    simpa using hα
  have hαE_nonneg : (0 : EReal) ≤ (α : EReal) := le_of_lt hαE_pos
  have hαE_not_le_zero : ¬ (α : EReal) ≤ 0 := not_le_of_gt hαE_pos
  have hαE_ne_bot : (α : EReal) ≠ ⊥ := by
    simp
  have hαE_ne_top : (α : EReal) ≠ ⊤ := by
    simp
  ext x
  -- Reduce both domain memberships to `≠ ⊤` and simplify the positive-scalar product criterion.
  rw [mem_effective_domain, mem_effective_domain, lt_top_iff_ne_top, lt_top_iff_ne_top]
  simp [EReal.mul_ne_top, hαE_nonneg, hαE_not_le_zero, hαE_ne_bot, hαE_ne_top]

/-- Every point of the effective domain admits a real height above its function value,
giving a point in the real epigraph. -/
theorem exists_mem_realEpigraph_of_mem_effective_domain {f : E → EReal} {x : E}
    (hx : x ∈ effective_domain f) : ∃ r : ℝ, (x, r) ∈ realEpigraph f := by
  rcases EReal.lt_iff_exists_real_btwn.mp (mem_effective_domain.mp hx) with ⟨r, hr, _⟩
  exact ⟨r, mem_realEpigraph.mpr (le_of_lt hr)⟩

-- Proof sketch: unfold the displayed real-epigraph set and `effective_domain`; if `f x ≤ y` with
-- `y : ℝ`, then
-- `(y : EReal) < ⊤`, so transitivity gives `f x < ⊤`.
/-- A point in the real epigraph projects to a point in the effective domain. -/
theorem mem_effective_domain_of_mem_realEpigraph {f : E → EReal} {x : E} {y : ℝ}
    (h : (x, y) ∈ realEpigraph f) : x ∈ effective_domain f := by
  -- Semantic recall: `EReal.coe_lt_top` is the canonical finite-value bridge for real heights.
  rw [mem_effective_domain]
  exact lt_of_le_of_lt (mem_realEpigraph.mp h) (EReal.coe_lt_top y)

/-- The first-coordinate image of the real epigraph of an extended-real-valued function is
its effective domain. -/
theorem fst_image_realEpigraph (f : E → EReal) :
    Prod.fst '' realEpigraph f = effective_domain f := by
  ext x
  constructor
  · rintro ⟨⟨y, r⟩, hr, hproj⟩
    change y = x at hproj
    subst x
    exact mem_effective_domain_of_mem_realEpigraph hr
  · intro hx
    obtain ⟨r, hr⟩ := exists_mem_realEpigraph_of_mem_effective_domain hx
    exact ⟨(x, r), hr, rfl⟩

section CoeReal

variable [NormedAddCommGroup E]

/-- Every point belongs to the interior of the effective domain of the `EReal` coercion of a
real-valued function. -/
theorem mem_interior_effective_domain_of_coe_real
    (f : E → ℝ) (x : E) :
    x ∈ interior (effective_domain (Function.toEReal f)) := by
  simp [effective_domain]

/-- A point of `E` canonically determines a point of the interior effective domain of the
`EReal` coercion of a real-valued function. -/
def interior_effective_domain_point_of_real
    (f : E → ℝ) (x : E) :
    interior (effective_domain (Function.toEReal f)) :=
  ⟨x, mem_interior_effective_domain_of_coe_real f x⟩

end CoeReal

/-- The effective domain of the sum of two functions that avoid bottom is the intersection of
their effective domains. -/
theorem effective_domain_add_eq_inter
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    effective_domain (fun x ↦ f x + g x) = effective_domain f ∩ effective_domain g := by
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · refine mem_effective_domain.mpr ?_
      by_contra hfx
      have hfx_top : f x = ⊤ := le_antisymm le_top (not_lt.mp hfx)
      have hsum_top : f x + g x = ⊤ := by
        simpa [hfx_top] using EReal.top_add_of_ne_bot (hg_ne_bot x)
      exact (ne_of_lt (mem_effective_domain.mp hx)) hsum_top
    · refine mem_effective_domain.mpr ?_
      by_contra hgx
      have hgx_top : g x = ⊤ := le_antisymm le_top (not_lt.mp hgx)
      have hsum_top : f x + g x = ⊤ := by
        simpa [hgx_top] using EReal.add_top_of_ne_bot (hf_ne_bot x)
      exact (ne_of_lt (mem_effective_domain.mp hx)) hsum_top
  · rintro ⟨hx, hy⟩
    -- Finite summands have a finite sum in `EReal`.
    exact mem_effective_domain.mpr <|
      EReal.add_lt_top (ne_of_lt (mem_effective_domain.mp hx))
        (ne_of_lt (mem_effective_domain.mp hy))

namespace ERealFunction

/-- A point belongs to the effective domain of the sum of two bottom-free functions
exactly when it belongs to both effective domains. -/
-- Proof sketch: finiteness of the extended-real sum is equivalent to finiteness of both
-- summands, because neither summand can take the value `⊥`.
theorem mem_effectiveDomain_pointwiseAdd_iff
    (f g : H → Set.Ioi (⊥ : EReal)) (x : H) :
    x ∈ effectiveDomain (f + g) ↔
      x ∈ effectiveDomain f ∧ x ∈ effectiveDomain g := by
  have h := effective_domain_add_eq_inter
    (f := fun y ↦ (f y : EReal)) (g := fun y ↦ (g y : EReal))
    (fun y ↦ (f y).property.ne') (fun y ↦ (g y).property.ne')
  rw [mem_effectiveDomain_iff, add_apply]
  change x ∈ effective_domain (fun y ↦ (f y : EReal) + (g y : EReal)) ↔ _
  rw [h]
  rfl

/-- If the effective domains of `f` and `g` meet, then the effective domain of `f + g` is
nonempty. -/
-- Proof sketch: pick a common point of the effective domains; both values are finite there, so
-- their sum is finite as well.
theorem effectiveDomain_add_nonempty_of_inter_nonempty
    (f g : H → Set.Ioi (⊥ : EReal))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    (effectiveDomain (f + g)).Nonempty := by
  rcases hdom with ⟨x, hx, hgx⟩
  refine ⟨x, ?_⟩
  -- A common effective-domain point is exactly a point of the effective domain of the sum.
  exact (mem_effectiveDomain_pointwiseAdd_iff f g x).2 ⟨hx, hgx⟩

section ContinuousLinear

variable {H : Type u} {K : Type v}
variable [SeminormedAddCommGroup H] [NormedSpace ℝ H]
variable [SeminormedAddCommGroup K] [NormedSpace ℝ K]

/-- If the range of `L` meets the effective domain of `g`, then the effective domain of `g ∘ L` is
nonempty. -/
-- Proof sketch: choose `x` with `L x` in the effective domain of `g`; then `x` lies in the
-- effective domain of the composite.
theorem effectiveDomain_comp_nonempty_of_range_inter_nonempty
    (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K)
    (hdom : (Set.range L ∩ effectiveDomain g).Nonempty) :
    (effectiveDomain (g ∘ L)).Nonempty := by
  rcases hdom with ⟨y, hy_range, hy_dom⟩
  rcases hy_range with ⟨x, rfl⟩
  -- A range point of `L` lying in the effective domain of `g` pulls back to a domain point.
  refine ⟨x, ?_⟩
  exact (mem_effective_domain_comp_iff (fun z ↦ (g z : EReal)) L x).2 hy_dom

end ContinuousLinear

end ERealFunction

/-- On the effective domain of the sum of two functions that avoid bottom, `toReal` of the sum
equals the sum of their `toReal` values. -/
theorem toReal_add_eq_of_mem_effective_domain_add
    {f g : E → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain (fun z ↦ f z + g z)) :
    (f x + g x).toReal = (f x).toReal + (g x).toReal := by
  have hx_fg : x ∈ effective_domain f ∩ effective_domain g := by
    simpa [effective_domain_add_eq_inter hf_ne_bot hg_ne_bot] using hx
  rcases hx_fg with ⟨hx_f, hx_g⟩
  -- Membership in the effective domains excludes `⊤`, while the hypotheses exclude `⊥`.
  exact
    EReal.toReal_add (ne_of_lt (mem_effective_domain.mp hx_f)) (hf_ne_bot x)
      (ne_of_lt (mem_effective_domain.mp hx_g)) (hg_ne_bot x)

/-- An extended-real-valued function with empty effective domain is constantly `⊤`. -/
lemma forall_eq_top_of_not_effectiveDomain_nonempty (h₁ : E → EReal)
    (h_empty : ¬ (effective_domain h₁).Nonempty) :
    ∀ x, h₁ x = ⊤ := by
  intro x
  by_cases hx : h₁ x = ⊤
  · exact hx
  -- Any finite point would contradict emptiness of the effective domain.
  · have hx_mem : x ∈ effective_domain h₁ := by
      rw [mem_effective_domain]
      exact lt_top_iff_ne_top.mpr hx
    exact False.elim (h_empty ⟨x, hx_mem⟩)

/-- The finite domain of an extended-real-valued function consists of the points in its
effective domain whose value is not `⊥`. -/
def finite_domain (f : E → EReal) : Set E :=
  {x | x ∈ effective_domain f ∧ f x ≠ ⊥}

/-- A point belongs to the finite domain exactly when it belongs to the effective domain and
the function value is not `⊥`. -/
@[simp] theorem mem_finite_domain {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ x ∈ effective_domain f ∧ f x ≠ ⊥ :=
  Iff.rfl

/-- A point belongs to the finite domain exactly when its value is neither `⊤` nor `⊥`. -/
theorem mem_finite_domain_iff {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ f x ≠ ⊤ ∧ f x ≠ ⊥ := by
  rw [mem_finite_domain, mem_effective_domain_iff_ne_top]

/-- The finite domain is nonempty exactly when the function takes a finite value somewhere. -/
theorem finite_domain_nonempty_iff {f : E → EReal} :
    (finite_domain f).Nonempty ↔ ∃ x, f x ≠ ⊤ ∧ f x ≠ ⊥ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, mem_finite_domain_iff.mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, mem_finite_domain_iff.mpr hx⟩

/-- Membership in the finite domain is equivalent to avoiding both infinities. -/
@[simp] theorem mem_finite_domain_iff_ne_top {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ f x ≠ ⊤ ∧ f x ≠ ⊥ :=
  _root_.mem_finite_domain_iff

/-- A point belongs to the finite domain exactly when its function value is a real coercion. -/
theorem mem_finite_domain_iff_exists_real {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ ∃ r : ℝ, f x = (r : EReal) := by
  constructor
  · intro hx
    rcases (mem_finite_domain_iff_ne_top.mp hx) with ⟨h_top, h_bot⟩
    exact ⟨(f x).toReal, (EReal.coe_toReal h_top h_bot).symm⟩
  · rintro ⟨r, hr⟩
    rw [mem_finite_domain_iff_ne_top]
    simp [hr]

/-- A point is in the finite domain of the pointwise sum exactly when it is in the finite
domains of both summands. The sum uses ordinary addition except that both mixed-infinity
pairs yield `⊤`. -/
theorem mem_finite_domain_pointwiseSum_iff {X : Type u} (f g : X → EReal) (x : X) :
    x ∈ finite_domain (EReal.pointwiseSum f g) ↔ x ∈ finite_domain f ∧ x ∈ finite_domain g := by
  rw [mem_finite_domain_iff_exists_real (f := EReal.pointwiseSum f g),
    mem_finite_domain_iff_exists_real (f := f), mem_finite_domain_iff_exists_real (f := g),
    EReal.pointwiseSum_apply]
  exact EReal.exists_real_eq_sumWithTopBotAsTop_iff (a := f x) (b := g x)

/-- The finite domain of the pointwise sum is the intersection of the finite domains of the
two summands. The sum uses ordinary addition except that both mixed-infinity pairs yield `⊤`. -/
theorem finite_domain_pointwiseSum_eq_inter {X : Type u} (f g : X → EReal) :
    finite_domain (EReal.pointwiseSum f g) = finite_domain f ∩ finite_domain g := by
  apply Set.ext
  intro x
  rw [Set.mem_inter_iff, mem_finite_domain_pointwiseSum_iff]

/-- A point lies in the intersection of the finite domain and the continuity locus of an
extended-real-valued function exactly when its value is the coercion of a real number and the
function is continuous there. -/
theorem mem_finite_domain_inter_continuousAt_iff {X : Type u} [TopologicalSpace X]
    (f : X → EReal) (x : X) :
    x ∈ finite_domain f ∩ {y | ContinuousAt f y} ↔
      (∃ r : ℝ, f x = (r : EReal)) ∧ ContinuousAt f x := by
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_finite_domain_iff_exists_real]

/-- The finite domain is the effective domain intersected with the locus where the value is not bottom. -/
theorem finite_domain_eq_effective_domain_inter_neBot {f : E → EReal} :
    finite_domain f = effective_domain f ∩ {x | f x ≠ ⊥} := by
  ext x
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_finite_domain]

/-- If a function never takes the value `⊥`, its finite domain equals its effective domain. -/
theorem finite_domain_eq_effective_domain {f : E → EReal} (h_ne_bot : ∀ x, f x ≠ ⊥) :
    finite_domain f = effective_domain f := by
  ext x
  simp [finite_domain, h_ne_bot x]

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite domain of an affine precomposition is the preimage of the finite domain. -/
@[simp] lemma finite_domain_precompose_affineMap_eq_preimage
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) :
    finite_domain (fun y ↦ f (φ y)) = φ ⁻¹' finite_domain f := by
  ext y
  simp [finite_domain, effective_domain]

end

section

variable {E : Type u} {ι : Type v} [Fintype ι]

open scoped BigOperators

omit [Fintype ι] in
/-- A finite sum of extended real values is not bottom if every summand is not bottom. -/
theorem finset_sum_ne_bot_of_forall_neBot
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) (x : E) :
    s.sum (fun i ↦ f i x) ≠ ⊥ :=
  EReal.finset_sum_ne_bot s (fun i ↦ f i x) (fun i hi ↦ h_ne_bot i hi x)

omit [Fintype ι] in
/-- For a finite family of functions that avoid bottom, a point belongs to the effective domain of
their sum exactly when it belongs to every summand’s effective domain. -/
theorem mem_effectiveDomain_finset_sumOn_iff_forall
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) (x : E) :
    x ∈ effective_domain (fun y ↦ s.sum (fun i ↦ f i y)) ↔
      ∀ i ∈ s, x ∈ effective_domain (f i) := by
  classical
  revert h_ne_bot
  refine Finset.induction_on s ?_ ?_
  · intro h_ne_bot
    simp [effective_domain]
  · intro i s hi ih h_ne_bot
    have hi_ne_bot : f i x ≠ ⊥ := h_ne_bot i (Finset.mem_insert_self i s) x
    have hs_ne_bot :
        s.sum (fun j ↦ f j x) ≠ ⊥ :=
      finset_sum_ne_bot_of_forall_neBot f s
        (fun j hj y ↦ h_ne_bot j (Finset.mem_insert_of_mem hj) y) x
    constructor
    · intro hx
      have hx_insert : f i x + s.sum (fun j ↦ f j x) < ⊤ := by
        simpa [effective_domain, Finset.sum_insert, hi] using hx
      have hx_ne_top : f i x + s.sum (fun j ↦ f j x) ≠ ⊤ := by
        exact lt_top_iff_ne_top.mp hx_insert
      have hsplit :
          f i x ≠ ⊤ ∧ s.sum (fun j ↦ f j x) ≠ ⊤ :=
        (EReal.add_ne_top_iff_ne_top₂ hi_ne_bot hs_ne_bot).mp hx_ne_top
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact lt_top_iff_ne_top.mpr hsplit.1
      · exact
          (ih (fun k hk y ↦ h_ne_bot k (Finset.mem_insert_of_mem hk) y)).mp
            (lt_top_iff_ne_top.mpr hsplit.2) j hj'
    · intro hx
      have hix : f i x ≠ ⊤ :=
        lt_top_iff_ne_top.mp (hx i (Finset.mem_insert_self i s))
      have hsx :
          s.sum (fun j ↦ f j x) ≠ ⊤ := by
        apply lt_top_iff_ne_top.mp
        exact
          (ih (fun k hk y ↦ h_ne_bot k (Finset.mem_insert_of_mem hk) y)).mpr
            (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      simpa [effective_domain, Finset.sum_insert, hi] using
        (lt_top_iff_ne_top.mpr <|
          (EReal.add_ne_top_iff_ne_top₂ hi_ne_bot hs_ne_bot).mpr ⟨hix, hsx⟩)

/-- The effective domain of a finite sum of functions that avoid bottom is the intersection of
their effective domains. -/
theorem effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot
    (f : ι → E → EReal) (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥) :
    effective_domain (fun y ↦ ∑ i, f i y) = ⋂ i, effective_domain (f i) := by
  classical
  ext x
  rw [Set.mem_iInter]
  simpa using
    mem_effectiveDomain_finset_sumOn_iff_forall
      f Finset.univ (fun i _ y ↦ h_ne_bot i y) x

omit [Fintype ι] in
/-- The effective domain of a sum over a finite set of functions that avoid bottom is the
intersection of the corresponding effective domains. -/
theorem effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) :
    effective_domain (fun y ↦ s.sum (fun i ↦ f i y)) = ⋂ i ∈ s, effective_domain (f i) := by
  classical
  ext x
  simpa [Set.mem_iInter] using
    mem_effectiveDomain_finset_sumOn_iff_forall f s h_ne_bot x

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a real linear functional leaves the effective domain of an extended-real-valued
function unchanged. -/
theorem effectiveDomain_sub_pairing_eq
    (h : E → EReal) (η : Module.Dual ℝ E) :
    effective_domain (fun z ↦ h z - (η z : EReal)) = effective_domain h := by
  ext x
  rw [mem_effective_domain, mem_effective_domain]
  constructor
  · intro hx
    by_contra htop
    have htop' : h x = ⊤ := le_antisymm le_top (not_lt.mp htop)
    have hnotlt : ¬ h x - (η x : EReal) < ⊤ := by
      simp [htop', sub_eq_add_neg]
    exact hnotlt hx
  · intro hx
    by_cases hbot : h x = ⊥
    · -- If `h x = ⊥`, subtracting a finite value keeps the value below `⊤`.
      simp [hbot, sub_eq_add_neg]
    · have htop : h x ≠ ⊤ := (lt_top_iff_ne_top.mp hx)
      have hshift_ne_top : h x + (-(η x : EReal)) ≠ ⊤ := by
        exact (EReal.add_ne_top_iff_ne_top₂ hbot (by simp)).2 ⟨htop, by simp⟩
      simpa [sub_eq_add_neg] using lt_top_iff_ne_top.mpr hshift_ne_top

/-- Subtracting a real linear functional from a function that avoids bottom preserves avoidance of
bottom. -/
theorem sub_pairing_neBot
    (h : E → EReal) (η : Module.Dual ℝ E)
    (h_ne_bot : ∀ z : E, h z ≠ ⊥) :
    ∀ z : E, (fun y ↦ h y - (η y : EReal)) z ≠ ⊥ := by
  intro z
  change h z + (-(η z : EReal)) ≠ ⊥
  intro hbot
  rcases EReal.add_eq_bot_iff.mp hbot with hh | hη
  · exact h_ne_bot z hh
  · exact EReal.coe_ne_top _ (EReal.neg_eq_bot_iff.mp hη)

end

section

open Filter
open scoped Topology

variable {E : Type u} [TopologicalSpace E] [FirstCountableTopology E] {g : E → EReal}

/-- In a first-countable domain, continuity of an extended-real-valued function on its effective
domain is equivalent to preservation of limits of sequences valued in that domain. -/
public theorem continuousOn_effective_domain_iff_subtype_seq_tendsto :
    ContinuousOn g (effective_domain g) ↔
      ∀ x : ℕ → effective_domain g, ∀ xstar : effective_domain g,
        Tendsto (fun n ↦ (x n : E)) atTop (𝓝 (xstar : E)) →
          Tendsto (fun n ↦ g (x n : E)) atTop (𝓝 (g (xstar : E))) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous, SeqContinuous]
  constructor
  · intro hg x xstar hx
    simpa using! hg ((tendsto_subtype_rng).2 hx)
  · intro hg x xstar hx
    simpa using! hg x xstar ((tendsto_subtype_rng).1 hx)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sufficiently short positive ray from an interior point of the effective domain remains
in the effective domain. -/
lemma exists_smallRightInterval_ray_subset_effectiveDomain
    (f : E → EReal) {x d : E} (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε → x + t • d ∈ effective_domain f := by
  -- Choose a ball around `x` inside the effective domain, then shrink the ray so the whole
  -- interval `t ∈ (0, ε]` stays strictly inside that ball.
  rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx) with ⟨R, hR_pos, hR_subset⟩
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let ε : ℝ := R / (2 * ‖d‖)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  refine ⟨ε, hε_pos, ?_⟩
  intro t ht
  have ht_mul : t * ‖d‖ ≤ ε * ‖d‖ := by
    exact mul_le_mul_of_nonneg_right ht.2 hnorm.le
  have htwo_norm : 2 * ‖d‖ ≠ 0 := by
    positivity
  have hε_mul : ε * ‖d‖ = R / 2 := by
    dsimp [ε]
    field_simp [htwo_norm]
  have hdist : dist (x + t • d) x < R := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht_mul, hR_pos]
  exact interior_subset (hR_subset (by simpa [Metric.mem_ball] using hdist))

end

/-- The effective domain is covered by sublevel sets at natural-number thresholds. -/
theorem effective_domain_eq_iUnion_realSublevelSet_nat {X : Type*} (g : X → EReal) :
    effective_domain g = ⋃ n : ℕ, realSublevelSet g (n : ℝ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (mem_effective_domain.mp hx)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact Set.mem_iUnion.mpr ⟨n, hr.le.trans (EReal.coe_le_coe_iff.mpr hn)⟩
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact hn.trans_lt (EReal.coe_lt_top (n : ℝ))
