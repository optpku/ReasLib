module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.EReal

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- A function with values strictly above bottom is Jensen convex on a nonempty subset of
its effective domain when it satisfies Jensen's inequality for coefficients strictly between
zero and one. No convexity assumption on the subset is imposed. -/
def IsConvexOn (f : H → Set.Ioi (⊥ : EReal)) (C : Set H) : Prop :=
  C.Nonempty ∧ C ⊆ effective_domain (fun x ↦ (f x : EReal)) ∧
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

end ERealFunction
