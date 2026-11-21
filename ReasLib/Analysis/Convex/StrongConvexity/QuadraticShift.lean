module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Data.EReal.Operations

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong convexity of an extended-real-valued function is equivalent to convexity on its
effective domain after subtracting the quadratic correction with coefficient `σ / 2`. -/
theorem is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      ConvexOn ℝ (effective_domain f)
        (fun x ↦ (f x).toReal - (σ / 2) * ‖x‖ ^ (2 : ℕ)) := by
  rw [is_strongly_convex_function_iff_strongConvexOn_toReal]
  constructor
  · rintro ⟨_, _, hf⟩
    simpa using (strongConvexOn_iff_convex.mp hf)
  · intro hf
    refine ⟨hσ, h_ne_bot, ?_⟩
    simpa using (strongConvexOn_iff_convex.mpr hf)

/-- Subtracting a finite real coercion from an `EReal` value different from `⊥` preserves
the property of being different from `⊥`. -/
lemma sub_coe_neBot_of_neBot {a : EReal} {r : ℝ} (ha : a ≠ ⊥) :
    a - (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => contradiction
  | top => simp
  | coe a =>
      rw [show ((a : EReal) - (r : EReal)) = (((a - r : ℝ) : EReal)) by
        simpa using (EReal.coe_sub a r).symm]
      exact EReal.coe_ne_bot _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Subtracting a finite real-valued function from an `EReal` function that avoids `⊥` preserves
its effective domain. -/
lemma effective_domain_sub_coe_eq
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    effective_domain (fun x ↦ f x - ((q x : ℝ) : EReal)) = effective_domain f := by
  ext x
  rw [mem_effective_domain, mem_effective_domain]
  constructor
  · intro hx
    rw [lt_top_iff_ne_top]
    intro htop
    simpa [htop] using hx
  · intro hx
    rw [lt_top_iff_ne_top] at hx ⊢
    have hfx : f x = (((f x).toReal : ℝ) : EReal) := by
      symm
      exact EReal.coe_toReal hx (h_ne_bot x)
    have hshift :
        f x - ((q x : ℝ) : EReal) = (((f x).toReal - q x : ℝ) : EReal) := by
      rw [hfx]
      simpa using (EReal.coe_sub (f x).toReal (q x)).symm
    rw [hshift]
    exact EReal.coe_ne_top _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- On the effective domain, `EReal.toReal` commutes with subtraction of a finite real coercion. -/
lemma toReal_sub_coe_eq
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain f) :
    (f x - ((q x : ℝ) : EReal)).toReal = (f x).toReal - q x := by
  have hx_ne_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  simpa using
    (EReal.toReal_sub hx_ne_top (h_ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _))

/-- An extended-real-valued function is strongly convex exactly when subtracting its quadratic
correction yields a convex extended-real-valued function. -/
theorem is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      is_convex_function
        (fun x ↦ f x - ((((σ / 2) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
  let q : E → ℝ := fun x ↦ (σ / 2) * ‖x‖ ^ (2 : ℕ)
  let g : E → EReal := fun x ↦ f x - ((q x : ℝ) : EReal)
  have hg_ne_bot : ∀ x ∈ effective_domain g, g x ≠ ⊥ := by
    intro x _hx
    exact sub_coe_neBot_of_neBot (a := f x) (r := q x) (h_ne_bot x)
  rw [is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
    (f := f) (σ := σ) hσ h_ne_bot]
  rw [is_convex_function_iff_convexOn_toReal (f := g) hg_ne_bot]
  rw [effective_domain_sub_coe_eq (f := f) (q := q) h_ne_bot]
  constructor
  · intro hf_convex
    refine hf_convex.congr ?_
    intro x hx
    simpa [g, q] using (toReal_sub_coe_eq (f := f) (q := q) h_ne_bot (x := x) hx).symm
  · intro hg_convex
    refine hg_convex.congr ?_
    intro x hx
    simpa [g, q] using toReal_sub_coe_eq (f := f) (q := q) h_ne_bot (x := x) hx

end
