/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.NNReal.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

universe u v

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- An extended-real-valued function is convex when its real epigraph is a convex subset
of `E × ℝ`. -/
def is_convex_function (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The predicate `is_convex_function` is equivalent to convexity of the real epigraph
`{(x, r) | f x ≤ r}`. -/
@[simp]
lemma is_convex_function_iff_convex_real_epigraph (f : E → EReal) :
    is_convex_function f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

end

open scoped BigOperators

section

variable {E : Type u}

/-- The real epigraph of a pointwise supremum is the intersection of the real epigraphs. -/
lemma realEpigraph_iSup_eq_iInter {ι : Type v} {f : ι → E → EReal} :
    {p : E × ℝ | (⨆ i : ι, f i p.1) ≤ (p.2 : EReal)} =
      ⋂ i : ι, {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)} := by
  -- Normalize the supremum inequality pointwise.
  ext p
  simp [iSup_le_iff]

end

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V]

/-- The real epigraph of an affine precomposition is the preimage of the real epigraph
under the product of the affine map and the identity on real heights. -/
lemma realEpigraph_precompose_affineMap_eq_preimage {f : V → EReal} (g : E →ᵃ[ℝ] V) :
    {p : E × ℝ | (f ∘ g) p.1 ≤ (p.2 : EReal)} =
      (g.prodMap (AffineMap.id ℝ ℝ)) ⁻¹' {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  -- Unfold the product affine map on coordinates.
  ext p
  simp [AffineMap.prodMap_apply]

/-- Precomposition by an affine map preserves convexity of an extended-real-valued function. -/
theorem is_convex_function_precompose_affineMap {f : V → EReal}
    (hf : is_convex_function f) (g : E →ᵃ[ℝ] V) :
    is_convex_function (f ∘ g) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  -- Rewrite the target epigraph as an affine preimage of the original epigraph.
  rw [realEpigraph_precompose_affineMap_eq_preimage]
  exact ((is_convex_function_iff_convex_real_epigraph f).1 hf).affine_preimage
    (g.prodMap (AffineMap.id ℝ ℝ))

/-- Precomposition by a linear map followed by a translation preserves convexity of an
extended-real-valued function. -/
theorem is_convex_function_precompose_linearMap_add {f : V → EReal}
    (hf : is_convex_function f) (A : E →ₗ[ℝ] V) (b : V) :
    is_convex_function (fun x ↦ f (A x + b)) := by
  simpa using
    is_convex_function_precompose_affineMap hf (A.toAffineMap + AffineMap.const ℝ E b)

end

section

variable {E : Type u}
variable [AddCommMonoid E] [Module ℝ E]

/-- A finite nonnegative weighted sum of convex extended-real-valued functions is convex
when each selected summand never takes the value `⊥`. -/
theorem is_convex_function_finset_nonneg_weighted_sum {ι : Type v} (s : Finset ι)
    {f : ι → E → EReal} (hf : ∀ i ∈ s, is_convex_function (f i))
    (h_ne_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i ∈ s, (((α i : ℝ) : EReal) * f i x)) := by
  -- Route correction: prove the owner by local zero/scalar/add closure lemmas, rather than
  -- routing back through the later binary wrapper that already depends on this theorem.
  have isConvexFunctionZero : is_convex_function (0 : E → EReal) := by
    -- The real epigraph of the zero function is `Set.univ ×ˢ Set.Ici 0`.
    rw [is_convex_function_iff_convex_real_epigraph]
    have hzeroEpigraph :
        {p : E × ℝ | (0 : E → EReal) p.1 ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext p
      simp [EReal.coe_nonneg]
    rw [hzeroEpigraph]
    exact convex_univ.prod (convex_Ici (0 : ℝ))
  have isConvexFunctionNonnegSmulOfNeBot :
      ∀ {g : E → EReal}, is_convex_function g → (∀ x, g x ≠ ⊥) → ∀ a : NNReal,
        is_convex_function (fun x ↦ (((a : ℝ) : EReal) * g x)) := by
    intro g hg hg_ne_bot a
    by_cases ha : a = 0
    · -- The zero scalar branch reduces to the zero function.
      simpa [ha] using isConvexFunctionZero
    · have ha_pos_nnreal : 0 < a := pos_iff_ne_zero.mpr ha
      have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha_pos_nnreal
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have ha_nonneg_ereal : (0 : EReal) ≤ (((a : ℝ) : EReal)) := by
        exact_mod_cast (show 0 ≤ (a : ℝ) from a.2)
      rw [is_convex_function_iff_convex_real_epigraph] at hg ⊢
      rw [convex_iff_add_mem] at hg ⊢
      intro p hp q hq t u ht hu htu
      rcases p with ⟨x, r⟩
      rcases q with ⟨y, s⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_setOf_eq] at hp hq ⊢
      have ha_pos_ereal : (0 : EReal) < (((a : ℝ) : EReal)) := by
        exact_mod_cast ha_pos
      have hx_top : g x ≠ ⊤ := by
        intro hx_top
        have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
          have hp' := hp
          simp [hx_top, EReal.mul_top_of_pos ha_pos_ereal] at hp'
        exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
      have hy_top : g y ≠ ⊤ := by
        intro hy_top
        have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
          have hq' := hq
          simp [hy_top, EReal.mul_top_of_pos ha_pos_ereal] at hq'
        exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
      have hx_mul_ne_bot : (((a : ℝ) : EReal) * g x) ≠ ⊥ := by
        rw [EReal.mul_ne_bot]
        constructor
        · exact Or.inl (by simp)
        constructor
        · exact Or.inr (hg_ne_bot x)
        constructor
        · exact Or.inl (by simp)
        · exact Or.inl ha_nonneg_ereal
      have hy_mul_ne_bot : (((a : ℝ) : EReal) * g y) ≠ ⊥ := by
        rw [EReal.mul_ne_bot]
        constructor
        · exact Or.inl (by simp)
        constructor
        · exact Or.inr (hg_ne_bot y)
        constructor
        · exact Or.inl (by simp)
        · exact Or.inl ha_nonneg_ereal
      have hx_real : (a : ℝ) * (g x).toReal ≤ r := by
        have hx_toReal := EReal.toReal_le_toReal hp hx_mul_ne_bot (by simp)
        simpa [EReal.toReal_mul, EReal.toReal_coe] using hx_toReal
      have hy_real : (a : ℝ) * (g y).toReal ≤ s := by
        have hy_toReal := EReal.toReal_le_toReal hq hy_mul_ne_bot (by simp)
        simpa [EReal.toReal_mul, EReal.toReal_coe] using hy_toReal
      have hx_mem : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simpa using EReal.le_coe_toReal hx_top
      have hy_mem : (y, (g y).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simpa using EReal.le_coe_toReal hy_top
      have hcombo := hg hx_mem hy_mem ht hu htu
      let z : E := t • x + u • y
      have hz_top : g z ≠ ⊤ := by
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (by simpa [z] using! hcombo)
      have hcombo_real :
          (g z).toReal ≤ t * (g x).toReal + u * (g y).toReal := by
        exact EReal.toReal_le_toReal
          (by simpa [z] using hcombo) (hg_ne_bot z) (EReal.coe_ne_top _)
      have hdiv_real :
          t * (g x).toReal + u * (g y).toReal ≤ t * (r / (a : ℝ)) + u * (s / (a : ℝ)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (by
              have : (g x).toReal * (a : ℝ) ≤ r := by simpa [mul_comm] using hx_real
              simpa [mul_comm] using (le_div_iff₀ ha_pos).mpr this)
            ht)
          (mul_le_mul_of_nonneg_left
            (by
              have : (g y).toReal * (a : ℝ) ≤ s := by simpa [mul_comm] using hy_real
              simpa [mul_comm] using (le_div_iff₀ ha_pos).mpr this)
            hu)
      have hscaled_real :
          (a : ℝ) * (g z).toReal ≤
            (a : ℝ) * (t * (r / (a : ℝ)) + u * (s / (a : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (le_trans hcombo_real hdiv_real) (show 0 ≤ (a : ℝ) by exact a.2)
      have hz_coe : g z = (((g z).toReal : ℝ) : EReal) := by
        exact (EReal.coe_toReal hz_top (hg_ne_bot z)).symm
      calc
        (((a : ℝ) : EReal) * g z)
            = (((a : ℝ) : EReal) * ((((g z).toReal : ℝ)) : EReal)) := by
              exact congrArg (fun w : EReal => (((a : ℝ) : EReal) * w)) hz_coe
        _ = ((((a : ℝ) * (g z).toReal : ℝ)) : EReal) := by
          rw [← EReal.coe_mul]
        _ ≤ (((((a : ℝ) * (t * (r / (a : ℝ)) + u * (s / (a : ℝ)))) : ℝ)) : EReal) := by
          exact_mod_cast hscaled_real
        _ = ((t * r + u * s : ℝ) : EReal) := by
          congr 1
          field_simp [ha_ne]
  have isConvexFunctionAddOfNeBot :
      ∀ {g h : E → EReal}, is_convex_function g → is_convex_function h →
        (∀ x, g x ≠ ⊥) → (∀ x, h x ≠ ⊥) → is_convex_function (fun x ↦ g x + h x) := by
    intro g h hg hh hg_ne_bot hh_ne_bot
    rw [is_convex_function_iff_convex_real_epigraph] at hg hh ⊢
    rw [convex_iff_add_mem] at hg hh ⊢
    intro p hp q hq a b ha hb hab
    rcases p with ⟨x, r⟩
    rcases q with ⟨y, s⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_setOf_eq] at hp hq ⊢
    have hxg_top : g x ≠ ⊤ := by
      intro hxg_top
      have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
        have hp' := hp
        simp [hxg_top, EReal.top_add_of_ne_bot (hh_ne_bot x)] at hp'
      exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
    have hxh_top : h x ≠ ⊤ := by
      intro hxh_top
      have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
        have hp' := hp
        simp [hxh_top, EReal.add_top_of_ne_bot (hg_ne_bot x)] at hp'
      exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
    have hyg_top : g y ≠ ⊤ := by
      intro hyg_top
      have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
        have hq' := hq
        simp [hyg_top, EReal.top_add_of_ne_bot (hh_ne_bot y)] at hq'
      exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
    have hyh_top : h y ≠ ⊤ := by
      intro hyh_top
      have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
        have hq' := hq
        simp [hyh_top, EReal.add_top_of_ne_bot (hg_ne_bot y)] at hq'
      exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
    have hx_real : (g x).toReal + (h x).toReal ≤ r := by
      have hx_toReal := EReal.toReal_le_toReal hp
        (EReal.add_ne_bot_iff.mpr ⟨hg_ne_bot x, hh_ne_bot x⟩) (by simp)
      simpa [EReal.toReal_add hxg_top (hg_ne_bot x) hxh_top (hh_ne_bot x)] using hx_toReal
    have hy_real : (g y).toReal + (h y).toReal ≤ s := by
      have hy_toReal := EReal.toReal_le_toReal hq
        (EReal.add_ne_bot_iff.mpr ⟨hg_ne_bot y, hh_ne_bot y⟩) (by simp)
      simpa [EReal.toReal_add hyg_top (hg_ne_bot y) hyh_top (hh_ne_bot y)] using hy_toReal
    have hxg_mem : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hxg_top
    have hxh_mem : (x, (h x).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hxh_top
    have hyg_mem : (y, (g y).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hyg_top
    have hyh_mem : (y, (h y).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hyh_top
    have hcombo_g := hg hxg_mem hyg_mem ha hb hab
    have hcombo_h := hh hxh_mem hyh_mem ha hb hab
    calc
      g (a • x + b • y) + h (a • x + b • y)
          ≤ ((((a * (g x).toReal + b * (g y).toReal) : ℝ)) : EReal)
            + ((((a * (h x).toReal + b * (h y).toReal) : ℝ)) : EReal) := by
            exact add_le_add hcombo_g hcombo_h
      _ = (((a * (g x).toReal + b * (g y).toReal)
            + (a * (h x).toReal + b * (h y).toReal) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
      _ = (((a * ((g x).toReal + (h x).toReal)
            + b * ((g y).toReal + (h y).toReal) : ℝ)) : EReal) := by
        congr 1
        ring
      _ ≤ ((a * r + b * s : ℝ) : EReal) := by
        exact_mod_cast add_le_add
          (mul_le_mul_of_nonneg_left hx_real ha)
          (mul_le_mul_of_nonneg_left hy_real hb)
  have weightedSumConvexAndNeBot :
      ∀ t : Finset ι,
        (∀ i ∈ t, is_convex_function (f i)) →
        (∀ i ∈ t, ∀ x, f i x ≠ ⊥) →
        is_convex_function (fun x ↦ ∑ i ∈ t, (((α i : ℝ) : EReal) * f i x))
          ∧ ∀ x, (∑ i ∈ t, (((α i : ℝ) : EReal) * f i x)) ≠ ⊥ := by
    classical
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro _ _
      -- The empty weighted sum is the zero function and never equals `⊥`.
      constructor
      · simpa using isConvexFunctionZero
      · intro x
        simp
    · intro i t hi ih ht_convex ht_ne_bot
      have htail := ih
        (fun j hj ↦ ht_convex j (Finset.mem_insert_of_mem hj))
        (fun j hj x ↦ ht_ne_bot j (Finset.mem_insert_of_mem hj) x)
      have hhead_convex :
          is_convex_function (fun x ↦ (((α i : ℝ) : EReal) * f i x)) := by
        -- The head summand is a nonnegative scalar multiple of a convex function.
        exact isConvexFunctionNonnegSmulOfNeBot (ht_convex i (Finset.mem_insert_self i t))
          (ht_ne_bot i (Finset.mem_insert_self i t)) (α i)
      have hhead_ne_bot :
          ∀ x, (((α i : ℝ) : EReal) * f i x) ≠ ⊥ := by
        intro x
        by_cases hα : α i = 0
        · simp [hα]
        · have hα_pos : 0 < (α i : ℝ) := NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr hα
          intro hbot
          have : f i x = ⊥ := by
            by_contra hfi
            have hmul_ne_bot : (((α i : ℝ) : EReal) * f i x) ≠ ⊥ := by
              rw [EReal.mul_ne_bot]
              constructor
              · exact Or.inl (by simp)
              constructor
              · exact Or.inr hfi
              constructor
              · exact Or.inl (by simp)
              · exact Or.inl (by exact_mod_cast (show 0 ≤ (α i : ℝ) from (α i).2))
            exact hmul_ne_bot hbot
          exact (ht_ne_bot i (Finset.mem_insert_self i t) x) this
      refine ⟨?_, ?_⟩
      · -- Combine the head summand and the tail sum using the local binary-add closure.
        simpa [Finset.sum_insert hi, Pi.add_apply] using
          isConvexFunctionAddOfNeBot hhead_convex htail.1 hhead_ne_bot htail.2
      · intro x
        have hsum_ne_bot :
            (((α i : ℝ) : EReal) * f i x) + ∑ j ∈ t, (((α j : ℝ) : EReal) * f j x) ≠ ⊥ :=
          (EReal.add_ne_bot_iff.mpr ⟨hhead_ne_bot x, htail.2 x⟩)
        simpa [Finset.sum_insert hi] using hsum_ne_bot
  exact (weightedSumConvexAndNeBot s hf h_ne_bot).1

/-- A nonnegative weighted sum of a finite family of convex extended-real-valued functions
is convex when each summand never takes the value `⊥`. -/
theorem is_convex_function_fintype_nonneg_weighted_sum {ι : Type v} [Fintype ι]
    {f : ι → E → EReal} (hf : ∀ i : ι, is_convex_function (f i))
    (h_ne_bot : ∀ i : ι, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i : ι, (((α i : ℝ) : EReal) * f i x)) := by
  simpa using
    is_convex_function_finset_nonneg_weighted_sum Finset.univ
      (fun i _ ↦ hf i) (fun i _ x ↦ h_ne_bot i x) α

/-- The pointwise sum of two convex extended-real-valued functions is convex when neither
summand ever takes the value `⊥`. -/
theorem is_convex_function_pointwise_add {f g : E → EReal}
    (hf : is_convex_function f) (hg : is_convex_function g)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_convex_function (f + g) := by
  let F : Fin 2 → E → EReal := fun i ↦ if i = 0 then f else g
  have hF : ∀ i : Fin 2, is_convex_function (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hf
    · simpa [F] using hg
  have hF_ne_bot : ∀ i : Fin 2, ∀ x, F i x ≠ ⊥ := by
    intro i x
    fin_cases i
    · simpa [F] using hf_ne_bot x
    · simpa [F] using hg_ne_bot x
  simpa [F, Fin.sum_univ_two, Pi.add_apply] using
    is_convex_function_finset_nonneg_weighted_sum Finset.univ
      (fun i _ ↦ hF i) (fun i _ x ↦ hF_ne_bot i x) (fun _ ↦ 1)

/-- The pointwise supremum of any family of convex extended-real-valued functions is convex. -/
theorem is_convex_function_iSup {ι : Type v} {f : ι → E → EReal}
    (hf : ∀ i : ι, is_convex_function (f i)) :
    is_convex_function (fun x ↦ ⨆ i : ι, f i x) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  -- Normalize the target epigraph to an intersection of known convex epigraphs.
  rw [realEpigraph_iSup_eq_iInter]
  exact convex_iInter fun i ↦ (is_convex_function_iff_convex_real_epigraph (f i)).1 (hf i)

end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

omit [AddCommMonoid E] [Module ℝ E] in
/-- If an extended-real-valued function excludes bottom on its effective domain, its real epigraph
agrees with the epigraph of its real-valued restriction to that domain. -/
theorem realEpigraph_eq_toRealEpigraphOnEffectiveDomain
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ effective_domain f ∧ (f p.1).toReal ≤ p.2} := by
  ext p
  constructor
  · intro hp
    -- Any point below a real height is automatically in the effective domain.
    have hp_dom : p.1 ∈ effective_domain f := by
      refine mem_effective_domain.mpr ?_
      exact lt_of_le_of_lt hp (by simp)
    refine ⟨hp_dom, ?_⟩
    -- Once `⊥` and `⊤` are excluded, `toReal` preserves the order relation.
    exact EReal.toReal_le_toReal hp (h_ne_bot _ hp_dom) (by simp)
  · rintro ⟨hp_dom, hp_toReal⟩
    have hp_top : f p.1 ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hp_dom)
    -- Rewrite `f p.1` back to the real coercion of its `toReal` value.
    calc
      f p.1 = (((f p.1).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal hp_top (h_ne_bot _ hp_dom)
      _ ≤ (p.2 : EReal) := EReal.coe_le_coe hp_toReal

omit [AddCommMonoid E] [Module ℝ E] in
/-- A weighted sum of two extended-real values in the effective domain equals the coercion of
the corresponding real sum when bottom is excluded on the domain. -/
private theorem weightedValue_eq_coe_toRealCombo
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + (1 - t : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  have hx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hy_top : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
  have hsub : (1 - t : EReal) = ((1 - t : ℝ) : EReal) := by
    norm_num
  -- Replace the `EReal` values by coerced real values, then combine the real arithmetic once.
  calc
    (t : EReal) * f x + (1 - t : EReal) * f y =
        (t : EReal) * (((f x).toReal : ℝ) : EReal) +
          (1 - t : EReal) * (((f y).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hx_top (h_ne_bot _ hx), EReal.coe_toReal hy_top (h_ne_bot _ hy)]
    _ = (((t * (f x).toReal : ℝ) : EReal) +
          (((1 - t) * (f y).toReal : ℝ) : EReal)) := by
      rw [hsub, EReal.coe_mul, EReal.coe_mul]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_add]

/-- A proper extended-real-valued function is convex if and only if its real-valued restriction
is convex on its effective domain. -/
private theorem isConvexFunction_iff_convexOnToRealOfProper
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness supplies the domainwise `⊥` exclusion needed for the epigraph identification.
  rw [is_convex_function_iff_convex_real_epigraph, convexOn_iff_convex_epigraph]
  rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (f := f)
    (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)]

/-- A proper extended-real-valued function is convex if and only if it satisfies the two-point
Jensen inequality between effective-domain points with weights in `[0, 1]`. -/
theorem is_convex_function_iff_segment_ineq [IsProperExtendedRealFunction f] :
    is_convex_function f ↔
      ∀ x ∈ effective_domain f, ∀ y ∈ effective_domain f, ∀ {t : ℝ},
        t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y := by
  constructor
  · intro hf x hx y hy t ht
    have hconv :
        ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
      (isConvexFunction_iff_convexOnToRealOfProper (f := f)).mp hf
    have hsum : t + (1 - t) = 1 := by
      linarith
    have hz : t • x + (1 - t) • y ∈ effective_domain f :=
      hconv.1 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
    have htoReal :
        (f (t • x + (1 - t) • y)).toReal ≤
          t * (f x).toReal + (1 - t) * (f y).toReal :=
      hconv.2 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
    -- Translate the real-valued Jensen inequality back into `EReal`.
    calc
      f (t • x + (1 - t) • y) =
          (((f (t • x + (1 - t) • y)).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz))
          (IsProperExtendedRealFunction.ne_bot (f := f) _)
      _ ≤ ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) :=
        EReal.coe_le_coe htoReal
      _ = (t : EReal) * f x + (1 - t : EReal) * f y := by
        symm
        exact weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z)
  · intro hseg
    -- Route correction: the reverse implication is rebuilt through `ConvexOn` on the finite-valued
    -- restriction, then transported back via the properness bridge.
    refine (isConvexFunction_iff_convexOnToRealOfProper (f := f)).mpr ?_
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hsegE :
          f (a • x + (1 - a) • y) ≤
            (a : EReal) * f x + (1 - a : EReal) * f y :=
        hseg x hx y hy ht
      have hweighted_eq :
          (a : EReal) * f x + (1 - a : EReal) * f y =
            ((a * (f x).toReal + (1 - a) * (f y).toReal : ℝ) : EReal) :=
        weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z) (t := a)
      have hweighted_top :
          (a : EReal) * f x + (1 - a : EReal) * f y < ⊤ := by
        rw [hweighted_eq]
        exact EReal.coe_lt_top _
      -- The right-hand side is finite, so the segment point stays in the effective domain.
      have hz :
          a • x + (1 - a) • y ∈ effective_domain f := by
        refine mem_effective_domain.mpr ?_
        exact lt_of_le_of_lt hsegE hweighted_top
      simpa [hab'] using hz
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hsegE :
          f (a • x + (1 - a) • y) ≤
            (a : EReal) * f x + (1 - a : EReal) * f y :=
        hseg x hx y hy ht
      have hweighted_eq :
          (a : EReal) * f x + (1 - a : EReal) * f y =
            ((a * (f x).toReal + (1 - a) * (f y).toReal : ℝ) : EReal) :=
        weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z) (t := a)
      have hweighted_ne_top :
          (a : EReal) * f x + (1 - a : EReal) * f y ≠ ⊤ := by
        rw [hweighted_eq]
        exact (EReal.coe_lt_top _).ne
      have hweighted_toReal :
          ((a : EReal) * f x + (1 - a : EReal) * f y).toReal =
            a * (f x).toReal + (1 - a) * (f y).toReal := by
        simpa using! congrArg EReal.toReal hweighted_eq
      have htoReal :
          (f (a • x + (1 - a) • y)).toReal ≤
            a * (f x).toReal + (1 - a) * (f y).toReal :=
        by
          -- Convert the `EReal` Jensen inequality to the real one after normalizing the RHS once.
          simpa [hweighted_toReal] using
            EReal.toReal_le_toReal hsegE
              (IsProperExtendedRealFunction.ne_bot (f := f) _)
              hweighted_ne_top
      simpa [hab'] using htoReal

namespace is_convex_function

/-- A proper convex extended-real-valued function satisfies the two-point Jensen inequality
on its effective domain. -/
theorem segment_ineq [IsProperExtendedRealFunction f] (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y :=
  (is_convex_function_iff_segment_ineq.mp hf) x hx y hy ht

end is_convex_function

/-- An extended-real-valued function excluding bottom on its effective domain is convex if
and only if its real-valued restriction is convex on that domain. -/
theorem is_convex_function_iff_convexOn_toReal
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Rewrite both notions into convexity of the same epigraph set.
  rw [is_convex_function_iff_convex_real_epigraph, convexOn_iff_convex_epigraph]
  rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (f := f) h_ne_bot]

/-- A proper extended-real-valued function is convex if and only if its real-valued restriction
is convex on its effective domain. -/
theorem is_convex_function_iff_convexOn_toReal_of_proper (f : E → EReal)
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness supplies the missing `⊥` exclusion required by the generic bridge.
  simpa using is_convex_function_iff_convexOn_toReal (f := f)
    (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)

/-- If a convex extended-real-valued function never takes the value `-∞` on its effective domain,
then its finite-valued restriction is convex on that domain. -/
theorem convexOn_toReal_of_is_convex_function (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- This is the forward direction of the bridge already proved above.
  exact (is_convex_function_iff_convexOn_toReal (f := f) h_ne_bot).mp hf

/-- If a proper extended-real-valued function is convex, then its finite-valued restriction is
convex on its effective domain. -/
theorem convexOn_toReal_of_is_convex_function_of_proper (f : E → EReal)
    [IsProperExtendedRealFunction f] (hf : is_convex_function f) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness turns the generic bridge into a direct equivalence.
  exact (is_convex_function_iff_convexOn_toReal_of_proper (f := f)).mp hf

/-- If an extended-real-valued function is convex, then its effective domain is a convex set. -/
theorem effective_domain_convex_of_is_convex_function (hf : is_convex_function f) :
    Convex ℝ (effective_domain f) := by
  have hf_epi :
      Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    (is_convex_function_iff_convex_real_epigraph f).mp hf
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  have hx_epi : (x, (f x).toReal) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    exact EReal.le_coe_toReal (ne_of_lt (mem_effective_domain.mp hx))
  have hy_epi : (y, (f y).toReal) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    exact EReal.le_coe_toReal (ne_of_lt (mem_effective_domain.mp hy))
  -- Project the convexity of the epigraph onto the first coordinate.
  have hcombo :
      f (a • x + b • y) ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) := by
    simpa using (convex_iff_add_mem.mp hf_epi) hx_epi hy_epi ha hb hab
  refine mem_effective_domain.mpr ?_
  have htop : ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) < ⊤ := by
    exact EReal.coe_lt_top _
  exact lt_of_le_of_lt hcombo htop

/-- The effective domain of a convex extended-real-valued function contains every convex
combination of two of its points with weights in `[0, 1]`. -/
theorem combo_mem_effective_domain_of_is_convex_function (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f)
    (hy : y ∈ effective_domain f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  have hconv : Convex ℝ (effective_domain f) :=
    effective_domain_convex_of_is_convex_function hf
  have hsum : t + (1 - t) = 1 := by
    linarith
  -- Apply convexity of the effective domain to the segment coefficients from `ht`.
  exact (convex_iff_add_mem.mp hconv) hx hy ht.1 (sub_nonneg.mpr ht.2) hsum

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a real linear functional from a convex extended-real-valued function that avoids
bottom preserves convexity. -/
theorem is_convex_function_sub_pairing
    (h : E → EReal) (η : Module.Dual ℝ E)
    (hconvex : is_convex_function h) (h_ne_bot : ∀ z : E, h z ≠ ⊥) :
    is_convex_function (fun z ↦ h z - (η z : EReal)) := by
  have hconvexToReal :
      ConvexOn ℝ (effective_domain h) (fun z ↦ (h z).toReal) :=
    convexOn_toReal_of_is_convex_function hconvex (fun z _ ↦ h_ne_bot z)
  have hpairConcave : ConcaveOn ℝ (effective_domain h) (fun z ↦ η z) := by
    simpa using LinearMap.concaveOn η hconvexToReal.1
  have hshiftConvexToReal :
      ConvexOn ℝ (effective_domain h) (fun z ↦ (h z).toReal - η z) := by
    simpa [Pi.sub_apply] using! hconvexToReal.sub hpairConcave
  have hrewrite :
      Set.EqOn
        (fun z ↦ ((h z - (η z : EReal)).toReal))
        (fun z ↦ (h z).toReal - η z)
        (effective_domain h) := by
    intro z hz
    have hz_top : h z ≠ ⊤ := lt_top_iff_ne_top.mp hz
    simpa [sub_eq_add_neg] using
      (EReal.toReal_add hz_top (h_ne_bot z) (by simp) (by simp :
        (-(η z : EReal)) ≠ ⊥))
  have hshift_ne_bot :
      ∀ z ∈ effective_domain (fun z ↦ h z - (η z : EReal)),
        (fun y ↦ h y - (η y : EReal)) z ≠ ⊥ := by
    intro z hz
    exact sub_pairing_neBot h η h_ne_bot z
  refine
    (is_convex_function_iff_convexOn_toReal hshift_ne_bot).2 ?_
  simpa [effectiveDomain_sub_pairing_eq h η] using
    hshiftConvexToReal.congr hrewrite.symm

end

namespace Function

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A convex real-valued function remains convex after coercion to `EReal`. -/
theorem toEReal_isConvexFunction
    {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) :
    is_convex_function ω.toEReal := by
  have hne_bot :
      ∀ x ∈ effective_domain ω.toEReal, ω.toEReal x ≠ ⊥ := by
    intro x hx
    simp [Function.toEReal]
  refine (is_convex_function_iff_convexOn_toReal hne_bot).2 ?_
  simpa [effective_domain, Function.toEReal] using hω


end

end Function

open scoped BigOperators
open Set
/-- A finite sum of concave functions is concave on a convex set, including the empty sum. -/
theorem ConcaveOn.finset_sum
    {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [DistribMulAction 𝕜 β]
    {d : Set E} (s : Finset ι) (f : ι → E → β)
    (hd : Convex 𝕜 d) (h : ∀ i ∈ s, ConcaveOn 𝕜 d (f i)) :
    ConcaveOn 𝕜 d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      refine ⟨hd, ?_⟩
      intro x hx y hy a b ha hb hab
      simp
  | @insert i s hi ih =>
      intro h
      have hiConc := h i (Finset.mem_insert_self i s)
      have hsConc := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi] using! hiConc.add hsConc
