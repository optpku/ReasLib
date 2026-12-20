/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Data.Real.Positive

/-!
# Positive scaling of extended-real-valued functions

Multiplying a function by a positive real scalar pulls its real epigraph
back along division of the height by that scalar. Positive scaling
preserves properness, lower semicontinuity, convexity, and effective-domain
membership. On the effective domain of a proper function, it scales the
real part by the same factor.

The module also specializes these facts to scaling an optimization penalty
by the reciprocal of a positive backtracking curvature.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 6 and 10.
-/

universe u

@[expose] public section

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- For a positive real scalar, scaling an extended-real-valued function pulls its real epigraph
back along division of the height coordinate by that scalar. -/
lemma realEpigraph_scaled_function_eq_preimage_of_pos
    (f : E → EReal) (lam : {r : ℝ // 0 < r}) :
    realEpigraph (((lam : EReal) • f)) =
      (fun p : E × ℝ ↦ (p.1, p.2 / (lam : ℝ))) ⁻¹' realEpigraph f := by
  ext p
  simp only [realEpigraph, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro hp
    rw [Pi.smul_apply, smul_eq_mul] at hp
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hp)
  · intro hp
    rw [EReal.coe_div] at hp
    rw [Pi.smul_apply, smul_eq_mul]
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hp' := (EReal.le_div_iff_mul_le hlam_pos hlam_top).1 hp
    simpa [mul_comm] using hp'

/-- Multiplication by a positive real scalar preserves properness, lower semicontinuity, and
convexity of an extended-real-valued function. -/
lemma scaled_function_proper_closed_convex_of_pos
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : Set.Ioi (0 : ℝ)) :
    IsProperExtendedRealFunction (((lam : EReal) • f)) ∧
      LowerSemicontinuous (((lam : EReal) • f)) ∧
      is_convex_function (((lam : EReal) • f)) := by
  have hlam_nonneg : (0 : EReal) ≤ (lam : ℝ) := by
    exact_mod_cast (show 0 ≤ (lam : ℝ) by exact le_of_lt (show 0 < (lam : ℝ) from lam.2))
  have hproper : IsProperExtendedRealFunction (((lam : EReal) • f)) := by
    refine ⟨?_, ?_⟩
    · intro x
      rw [Pi.smul_apply, smul_eq_mul]
      exact
        (EReal.mul_ne_bot _ _).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hf_proper.ne_bot x),
            Or.inl (EReal.coe_ne_top _), Or.inl hlam_nonneg⟩
    · rcases hf_proper.effective_domain_nonempty with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [mem_effective_domain, Pi.smul_apply, smul_eq_mul]
      exact
        lt_top_iff_ne_top.mpr <|
          (EReal.mul_ne_top _ _).2
            ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hlam_nonneg,
              Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hx).ne⟩
  have hclosed : LowerSemicontinuous (((lam : EReal) • f)) := by
    refine (lowerSemicontinuous_iff_isClosed_real_epigraph _).2 ?_
    have hcontinuous : Continuous (fun p : E × ℝ ↦ (p.1, p.2 / (lam : ℝ))) :=
      continuous_fst.prodMk (continuous_snd.div_const (lam : ℝ))
    exact (congrArg IsClosed (realEpigraph_scaled_function_eq_preimage_of_pos f lam)).mpr
      (IsClosed.preimage hcontinuous
        ((lowerSemicontinuous_iff_isClosed_real_epigraph f).1 hf_closed))
  have hconvex : is_convex_function (((lam : EReal) • f)) := by
    rw [is_convex_function]
    intro p hp q hq a b ha hb hab
    have hp0 : ((lam : EReal) • f) p.1 ≤ (p.2 : EReal) := by
      simpa [Set.mem_ofPred_eq] using hp
    have hq0 : ((lam : EReal) • f) q.1 ≤ (q.2 : EReal) := by
      simpa [Set.mem_ofPred_eq] using hq
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hp' : (p.1, p.2 / (lam : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
      rw [Set.mem_ofPred_eq, EReal.coe_div]
      rw [Pi.smul_apply, smul_eq_mul] at hp0
      exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hp0)
    have hq' : (q.1, q.2 / (lam : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
      rw [Set.mem_ofPred_eq, EReal.coe_div]
      rw [Pi.smul_apply, smul_eq_mul] at hq0
      exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hq0)
    have hcombo := hf_convex hp' hq' ha hb hab
    have hdivr :
        a * (p.2 / (lam : ℝ)) + b * (q.2 / (lam : ℝ)) =
          (a * p.2 + b * q.2) / (lam : ℝ) := by
      field_simp [(show 0 < (lam : ℝ) from lam.2).ne']
    have hcombo' :
        f (a • p.1 + b • q.1) ≤ ((((a * p.2 + b * q.2) / (lam : ℝ) : ℝ)) : EReal) := by
      simpa [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hdivr] using hcombo
    rw [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    rw [EReal.coe_div] at hcombo'
    have hscaled := (EReal.le_div_iff_mul_le hlam_pos hlam_top).1 hcombo'
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      hscaled
  exact ⟨hproper, hclosed, hconvex⟩


variable (f : E → EReal) (μ : PosReal)

/-- Multiplication by a positive scalar preserves properness of an extended-real-valued function. -/
lemma scaled_function_proper_of_pos
    (hf_proper : IsProperExtendedRealFunction f) :
    IsProperExtendedRealFunction (((μ : EReal) • f)) := by
  have hμ_nonneg : (0 : EReal) ≤ (μ : ℝ) := by
    exact_mod_cast μ.2.le
  refine ⟨?_, ?_⟩
  · intro x
    -- A positive finite scalar cannot create the value `⊥`.
    rw [Pi.smul_apply, smul_eq_mul]
    exact
      (EReal.mul_ne_bot _ _).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hf_proper.ne_bot x),
          Or.inl (EReal.coe_ne_top _), Or.inl hμ_nonneg⟩
  · rcases hf_proper.effective_domain_nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    -- A finite point of `f` stays finite after multiplication by `μ > 0`.
    rw [mem_effective_domain, Pi.smul_apply, smul_eq_mul]
    exact
      lt_top_iff_ne_top.mpr <|
        (EReal.mul_ne_top _ _).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hμ_nonneg,
            Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hx).ne⟩
/-- Under properness, positive scaling preserves the effective domain of an extended-real-valued function. -/
lemma mem_effective_domain_scaled_function_iff
    (hf_proper : IsProperExtendedRealFunction f) (x : E) :
    x ∈ effective_domain (((μ : EReal) • f)) ↔ x ∈ effective_domain f := by
  constructor
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    refine lt_top_iff_ne_top.mpr ?_
    intro hfx_top
    have hx_top : (((μ : EReal) • f) x) = ⊤ := by
      rw [Pi.smul_apply, smul_eq_mul, hfx_top]
      exact EReal.coe_mul_top_of_pos μ.2
    exact (lt_irrefl (⊤ : EReal)) (hx_top ▸ hx)
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    rw [Pi.smul_apply, smul_eq_mul]
    exact
      lt_top_iff_ne_top.mpr <|
        (EReal.mul_ne_top _ _).2
          ⟨Or.inl (EReal.coe_ne_bot _),
            Or.inl (by exact_mod_cast μ.2.le : (0 : EReal) ≤ (μ : ℝ)),
            Or.inl (EReal.coe_ne_top _), Or.inr hx.ne⟩
/-- On the effective domain, the real value of a positively scaled function is the scalar multiple of the original real value. -/
lemma scaled_function_value_toReal_eq_mul
    (y : E) (hy : y ∈ effective_domain f) :
    ((((μ : EReal) • f) y).toReal) = (μ : ℝ) * (f y).toReal := by
  -- Rewrite the scaled value pointwise and use the multiplicative `toReal` identity.
  rw [Pi.smul_apply, smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe]
/-- Multiplication by a positive scalar preserves convexity of an extended-real-valued function. -/
lemma scaled_function_convex_of_pos
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) :
    is_convex_function (((μ : EReal) • f)) := by
  -- Use the epigraph definition, then rescale the second coordinate by `μ`.
  rw [is_convex_function]
  intro p hp q hq a b ha hb hab
  have hp0 : ((μ : EReal) • f) p.1 ≤ (p.2 : EReal) := by
    simpa [Set.mem_ofPred_eq] using hp
  have hq0 : ((μ : EReal) • f) q.1 ≤ (q.2 : EReal) := by
    simpa [Set.mem_ofPred_eq] using hq
  have hμ_pos : (0 : EReal) < (μ : ℝ) := by
    exact_mod_cast (show 0 < (μ : ℝ) from μ.2)
  have hμ_top : ((μ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hp' : (p.1, p.2 / (μ : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
    -- Endpoint membership for the scaled epigraph is equivalent to membership in the original one.
    rw [Set.mem_ofPred_eq, EReal.coe_div]
    rw [Pi.smul_apply, smul_eq_mul] at hp0
    exact (EReal.le_div_iff_mul_le hμ_pos hμ_top).2 (by simpa [mul_comm] using hp0)
  have hq' : (q.1, q.2 / (μ : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, EReal.coe_div]
    rw [Pi.smul_apply, smul_eq_mul] at hq0
    exact (EReal.le_div_iff_mul_le hμ_pos hμ_top).2 (by simpa [mul_comm] using hq0)
  have hcombo := hf_convex hp' hq' ha hb hab
  have hdivr :
      a * (p.2 / (μ : ℝ)) + b * (q.2 / (μ : ℝ)) =
        (a * p.2 + b * q.2) / (μ : ℝ) := by
    field_simp [(show 0 < (μ : ℝ) from μ.2).ne']
  have hcombo' :
      f (a • p.1 + b • q.1) ≤ ((((a * p.2 + b * q.2) / (μ : ℝ) : ℝ)) : EReal) := by
    simpa [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hdivr] using hcombo
  rw [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
  rw [EReal.coe_div] at hcombo'
  have hscaled := (EReal.le_div_iff_mul_le hμ_pos hμ_top).1 hcombo'
  simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
    hscaled

/-- Scaling a proper penalty `g` by the reciprocal of a positive curvature preserves its
effective domain. -/
lemma scaled_backtracking_penalty_effective_domain_eq
    (g : E → EReal) [IsProperExtendedRealFunction g] (Lk : PosReal) :
    effective_domain ((((1 / Lk : PosReal) : EReal) • g)) = effective_domain g := by
  -- Compare domain membership pointwise through the positive-scaling equivalence.
  ext x
  exact mem_effective_domain_scaled_function_iff g (1 / Lk : PosReal) inferInstance x

namespace ScaledBacktrackingPenalty

/-- Positive reciprocal scaling preserves properness of the backtracking penalty. -/
instance instIsProper
    (g : E → EReal) [IsProperExtendedRealFunction g] (Lk : PosReal) :
    IsProperExtendedRealFunction ((((1 / Lk : PosReal) : EReal) • g)) :=
  scaled_function_proper_of_pos g (1 / Lk : PosReal) inferInstance

end ScaledBacktrackingPenalty

/-- Scaling a proper, lower semicontinuous, convex penalty by the reciprocal of a positive
curvature preserves all three properties. -/
lemma scaled_backtracking_penalty_proper_closed_convex
    (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (Lk : PosReal) :
    IsProperExtendedRealFunction ((((1 / Lk : PosReal) : EReal) • g)) ∧
      LowerSemicontinuous ((((1 / Lk : PosReal) : EReal) • g)) ∧
      is_convex_function ((((1 / Lk : PosReal) : EReal) • g)) := by
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  simpa using
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex (1 / Lk)

end
