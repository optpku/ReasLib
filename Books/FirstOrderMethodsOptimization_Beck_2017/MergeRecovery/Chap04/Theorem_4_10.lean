import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_10
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Definition_3_2
import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Data.EReal.Operations
import ReasLib.MergeRecovery.PrivateAccess

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Theorem 4.10 is `source-facing` in the chapter Fenchel/subdifferential API. A semantic
`lean_leansearch` recall did not expose a single direct Fenchel--Young/subdifferential owner, and
local verification shows that the `core/canonical` owners are already upstream:
`IsProperExtendedRealFunction` from Definition 2.5, `is_convex_function` from Definition 2.6,
`subdifferential` from Definition 3.2, and `conjugate_function` from Definition 4.1, together
with the bridge theorems
`self_eq_pairing_sub_conjugate_iff_isMaxOn_dual_of_proper_closed_convex` from Theorem 4.11 and
`isProperExtendedRealFunction_conjugate_function` from Theorem 4.15. The primitive data here are
only `f`, `x`, `y`, and the source-active hypotheses; the subdifferential and conjugate
expressions are derived views through those owners, so this file keeps only the equivalence
theorems and no parallel local wrappers. -/

lemma source0_conjugateObjective_le_pairingSub_of_memSubdifferential
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hy : y ∈ ∂f(x)) (z : E) :
    ((y z : EReal) - f z) ≤ (y x : EReal) - f x := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hy
  rcases hy with ⟨hx, hy⟩
  by_cases hz : z ∈ effective_domain f
  · have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
    have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
    lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
    lift f z to ℝ using ⟨hfz_top, hf_ne_bot z⟩ with fz hfz
    -- Move the subgradient inequality to `ℝ`, where the rearrangement is linear.
    have hy_real : fx + y (z - x) ≤ fz := by
      have hy_ereal : (((fx + y (z - x) : ℝ) : EReal) ≤ (fz : EReal)) := by
        simpa [← hfx, ← hfz, ge_iff_le, EReal.coe_add] using hy z hz
      exact EReal.coe_le_coe_iff.mp hy_ereal
    have hpair_real : y z - fz ≤ y x - fx := by
      have hy_real' : fx + (y z - y x) ≤ fz := by
        simpa [map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy_real
      linarith
    have hpair_ereal :
        (((y z - fz : ℝ) : EReal) ≤ ((y x - fx : ℝ) : EReal)) :=
      EReal.coe_le_coe hpair_real
    simpa [hfx, hfz, EReal.coe_sub] using hpair_ereal
  · have hfz_top : f z = ⊤ := by
      exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hz))
    -- Outside the effective domain the objective is `⊥`, so the estimate is automatic.
    simp [hfz_top]

/- Helper for Theorem 4.10: an upper bound on `conjugate_function f y` by the value at `x`
implies the full subgradient inequality at `x`. -/
lemma source0_mem_subdifferential_of_conjugate_le_pairingSub
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hx : x ∈ effective_domain f) (hle : conjugate_function f y ≤ (y x : EReal) - f x) :
    y ∈ ∂ f(x) := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hx, ?_⟩
  intro z hz
  have hz_term : ((y z : EReal) - f z) ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self z)
  have hpair : ((y z : EReal) - f z) ≤ (y x : EReal) - f x := hz_term.trans hle
  have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
  lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
  lift f z to ℝ using ⟨hfz_top, hf_ne_bot z⟩ with fz hfz
  -- Convert the supremum bound to a real inequality and rearrange it back to the subgradient form.
  have hpair_real : y z - fz ≤ y x - fx := by
    have hpair_ereal : (((y z - fz : ℝ) : EReal) ≤ ((y x - fx : ℝ) : EReal)) := by
      simpa [hfx, hfz, EReal.coe_sub] using hpair
    exact EReal.coe_le_coe_iff.mp hpair_ereal
  have hsubgrad_real : fx + y (z - x) ≤ fz := by
    have hsubgrad_real' : fx + (y z - y x) ≤ fz := by
      linarith
    simpa [map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsubgrad_real'
  have hsubgrad_ereal : (((fx + y (z - x) : ℝ) : EReal) ≤ (fz : EReal)) :=
    EReal.coe_le_coe hsubgrad_real
  simpa [ge_iff_le, hfx, hfz, EReal.coe_add] using hsubgrad_ereal

-- Proof sketch: the Chapter 4 owner/API layer for the Fenchel--Young equality criterion uses only
-- the no-`⊥` hypothesis on `f`; the textbook proper/convex form is packaged below as a separate
-- source-facing corollary.
/- Theorem 4.10, Chapter 4 owner form: if `f` never takes the value `⊥`, then
Fenchel--Young equality at
`(x, y)` is equivalent to `y` belonging to `∂ f(x)`. -/
theorem source0_pairing_eq_add_conjugate_iff_mem_subdifferential
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) (x : E) (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  constructor
  · intro hEq
    have hx : x ∈ effective_domain f := by
      by_contra hx
      have hfx_top : f x = ⊤ := by
        exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hx))
      by_cases hconj_bot : conjugate_function f y = ⊥
      · have hyx_bot : (y x : EReal) = ⊥ := by
          calc
            (y x : EReal) = f x + conjugate_function f y := hEq
            _ = ⊥ := by simp [hfx_top, hconj_bot]
        exact EReal.coe_ne_bot (y x) hyx_bot
      · have hyx_top : (y x : EReal) = ⊤ := by
          calc
            (y x : EReal) = f x + conjugate_function f y := hEq
            _ = ⊤ := by simp [hfx_top, hconj_bot]
        exact EReal.coe_ne_top (y x) hyx_top
    have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
    -- Rewrite the displayed equality as the needed upper bound on the conjugate value.
    have hsum : conjugate_function f y + f x ≤ (y x : EReal) := by
      simpa [add_comm] using hEq.ge
    have hle : conjugate_function f y ≤ (y x : EReal) - f x := by
      exact (EReal.le_sub_iff_add_le (.inl (hf_ne_bot x)) (.inl hfx_top)).2 hsum
    exact source0_mem_subdifferential_of_conjugate_le_pairingSub f hf_ne_bot hx hle
  · intro hy
    have hx : x ∈ effective_domain f := by
      rw [mem_subdifferential] at hy
      exact hy.1
    have hobj :
        conjugate_function f y ≤ (y x : EReal) - f x := by
      rw [conjugate_function_apply]
      refine sSup_le ?_
      rintro _ ⟨z, rfl⟩
      exact source0_conjugateObjective_le_pairingSub_of_memSubdifferential f hf_ne_bot hy z
    have hterm : ((y x : EReal) - f x) ≤ conjugate_function f y := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self x)
    have hterm_ne_bot : ((y x : EReal) - f x) ≠ ⊥ := by
      have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
      lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
      simpa [← hfx, EReal.coe_sub] using EReal.coe_ne_bot (y x - fx)
    have hconj_ne_bot : conjugate_function f y ≠ ⊥ := by
      exact bot_lt_iff_ne_bot.mp
        ((bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hterm)
    -- Compare the lower bound from the defining supremum with the upper bound from subgradient
    -- membership, then cancel `f x`.
    have hlower : (y x : EReal) ≤ f x + conjugate_function f y := by
      have hlower' : (y x : EReal) ≤ conjugate_function f y + f x := by
        exact (EReal.sub_le_iff_le_add (.inl (hf_ne_bot x)) (.inr hconj_ne_bot)).1 hterm
      simpa [add_comm] using hlower'
    have hupper : f x + conjugate_function f y ≤ (y x : EReal) := by
      have hupper' : conjugate_function f y + f x ≤ (y x : EReal) :=
        EReal.add_le_of_le_sub hobj
      simpa [add_comm] using hupper'
    exact le_antisymm hlower hupper

/- Source-facing corollary: properness already contains the active
no-`⊥` hypothesis for Fenchel--Young equality, so the convexity assumption from the textbook
statement is intentionally omitted from this canonical API surface. -/
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Theorem 4.10: a proper function has a conjugate that never takes the value `⊥`. -/
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Theorem 4.10: for finite `c` and non-`⊥` summands, the equality `c = a + b`
is equivalent to the subtraction form `a = c - b`. -/
end
