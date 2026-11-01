import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import ReasLib.MergeRecovery.PrivateAccess

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

section

variable [InnerProductSpace ℝ E] [ProperSpace E]

/- Helper for Theorem 6.30: the real epigraph of a positively scaled function is the preimage of
the original real epigraph under the affine rescaling `(x, t) ↦ (x, t / λ)`. -/
lemma source0_realEpigraph_scaled_function_eq_preimage_of_pos
    (f : E → EReal) (lam : PosReal) :
    realEpigraph (((lam : EReal) • f)) =
      (fun p : E × ℝ ↦ (p.1, p.2 / (lam : ℝ))) ⁻¹' realEpigraph f := by
  ext p
  simp only [realEpigraph, Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · intro hp
    -- Positive division rewrites the scaled epigraph inequality back to the original epigraph.
    rw [Pi.smul_apply, smul_eq_mul] at hp
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hp)
  · intro hp
    -- Multiplying the divided height by the positive parameter recovers the scaled inequality.
    rw [EReal.coe_div] at hp
    rw [Pi.smul_apply, smul_eq_mul]
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hp' := (EReal.le_div_iff_mul_le hlam_pos hlam_top).1 hp
    simpa [mul_comm] using hp'

/- Helper for Theorem 6.30: positive scaling preserves properness, lower semicontinuity, and
convexity of an extended-real-valued function. -/
lemma source0_scaled_function_proper_closed_convex_of_pos
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (lam : PosReal) :
    IsProperExtendedRealFunction (((lam : EReal) • f)) ∧
      LowerSemicontinuous (((lam : EReal) • f)) ∧
      is_convex_function (((lam : EReal) • f)) := by
  have hlam_nonneg : (0 : EReal) ≤ (lam : ℝ) := by
    exact_mod_cast (show 0 ≤ (lam : ℝ) by exact le_of_lt (show 0 < (lam : ℝ) from lam.2))
  have hproper : IsProperExtendedRealFunction (((lam : EReal) • f)) := by
    refine ⟨?_, ?_⟩
    · intro x
      -- Properness keeps `⊥` excluded because a positive finite scalar cannot create it.
      rw [Pi.smul_apply, smul_eq_mul]
      exact
        (EReal.mul_ne_bot _ _).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hf_proper.ne_bot x),
            Or.inl (EReal.coe_ne_top _), Or.inl hlam_nonneg⟩
    · rcases hf_proper.effective_domain_nonempty with ⟨x, hx⟩
      -- A finite point of `f` stays finite after multiplication by a positive finite scalar.
      refine ⟨x, ?_⟩
      rw [mem_effective_domain, Pi.smul_apply, smul_eq_mul]
      exact
        lt_top_iff_ne_top.mpr <|
          (EReal.mul_ne_top _ _).2
            ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hlam_nonneg,
              Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hx).ne⟩
  have hclosed : LowerSemicontinuous (((lam : EReal) • f)) := by
    -- Route correction: the closedness step is handled on real epigraphs, not by raw `EReal`
    -- multiplication continuity at `⊤` and `⊥`.
    rw [lowerSemicontinuous_iff_isClosed_real_epigraph]
    simpa [source0_realEpigraph_scaled_function_eq_preimage_of_pos] using
      IsClosed.preimage (by fun_prop)
        ((lowerSemicontinuous_iff_isClosed_real_epigraph f).1 hf_closed)
  have hconvex : is_convex_function (((lam : EReal) • f)) := by
    rw [is_convex_function]
    intro p hp q hq a b ha hb hab
    have hp0 : ((lam : EReal) • f) p.1 ≤ (p.2 : EReal) := by
      simpa [Set.mem_setOf_eq] using hp
    have hq0 : ((lam : EReal) • f) q.1 ≤ (q.2 : EReal) := by
      simpa [Set.mem_setOf_eq] using hq
    have hlam_pos : (0 : EReal) < (lam : ℝ) := by
      exact_mod_cast (show 0 < (lam : ℝ) from lam.2)
    have hlam_top : ((lam : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hp' : (p.1, p.2 / (lam : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
      -- Endpoint membership for the scaled epigraph is equivalent to membership in the rescaled
      -- original epigraph.
      rw [Set.mem_setOf_eq, EReal.coe_div]
      rw [Pi.smul_apply, smul_eq_mul] at hp0
      exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hp0)
    have hq' : (q.1, q.2 / (lam : ℝ)) ∈ {r : E × ℝ | f r.1 ≤ (r.2 : EReal)} := by
      rw [Set.mem_setOf_eq, EReal.coe_div]
      rw [Pi.smul_apply, smul_eq_mul] at hq0
      exact (EReal.le_div_iff_mul_le hlam_pos hlam_top).2 (by simpa [mul_comm] using hq0)
    have hcombo := hf_convex hp' hq' ha hb hab
    have hdivr :
        a * (p.2 / (lam : ℝ)) + b * (q.2 / (lam : ℝ)) =
          (a * p.2 + b * q.2) / (lam : ℝ) := by
      field_simp [(show 0 < (lam : ℝ) from lam.2).ne']
    have hcombo' :
        f (a • p.1 + b • q.1) ≤ ((((a * p.2 + b * q.2) / (lam : ℝ) : ℝ)) : EReal) := by
      simpa [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hdivr] using hcombo
    rw [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
    rw [EReal.coe_div] at hcombo'
    have hscaled := (EReal.le_div_iff_mul_le hlam_pos hlam_top).1 hcombo'
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      hscaled
  exact ⟨hproper, hclosed, hconvex⟩

/- Helper for Theorem 6.30: subtracting a finite real constant from a finite extended-real value
agrees with subtraction in the real line after applying `toReal`. -/
@[deprecated projection_mapping_sublevel_eq_effective_domain (since := "2026-10-19")] alias source0_projection_mapping_sublevel_eq_projection_effective_domain_of_projection_mem_sublevel := projection_mapping_sublevel_eq_effective_domain

@[deprecated projection_mapping_sublevel_eq_scaled_prox (since := "2026-10-19")] alias source0_projection_mapping_sublevel_eq_scaled_prox_of_level_set_projection_residual_eq_zero := projection_mapping_sublevel_eq_scaled_prox

-- Proof sketch: let `v₁ ∈ prox[λ₁ f] x` and `v₂ ∈ prox[λ₂ f] x` with `0 ≤ λ₁ ≤ λ₂`. Compare the
-- two optimality inequalities for the proximal objectives at `v₁` and `v₂`; subtracting them
-- shows `f v₂ ≤ f v₁`. Translating by the constant level `α` gives the claimed monotonicity of
-- the residual function.
/- Theorem 6.30 (3): the residual function `λ ↦ level_set_projection_residual f α x λ` is
nonincreasing on the nonnegative reals. -/
end

end
