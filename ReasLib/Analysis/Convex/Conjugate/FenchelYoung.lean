module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
public import ReasLib.Data.EReal.Operations

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A subgradient at `x` bounds every term in the defining supremum of the Fenchel conjugate. -/
public lemma conjugateObjective_le_pairingSub_of_memSubdifferential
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
    simp [hfz_top]

/-- A conjugate upper bound by the pairing difference at `x` implies subdifferential membership. -/
public lemma mem_subdifferential_of_conjugate_le_pairingSub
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

/-- If `f` never takes `⊥`, Fenchel–Young equality is equivalent to subdifferential membership. -/
public theorem pairing_eq_add_conjugate_iff_mem_subdifferential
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
    have hsum : conjugate_function f y + f x ≤ (y x : EReal) := by
      simpa [add_comm] using hEq.ge
    have hle : conjugate_function f y ≤ (y x : EReal) - f x := by
      exact (EReal.le_sub_iff_add_le (.inl (hf_ne_bot x)) (.inl hfx_top)).2 hsum
    exact mem_subdifferential_of_conjugate_le_pairingSub f hf_ne_bot hx hle
  · intro hy
    have hx : x ∈ effective_domain f := by
      rw [mem_subdifferential] at hy
      exact hy.1
    have hobj :
        conjugate_function f y ≤ (y x : EReal) - f x := by
      rw [conjugate_function_apply]
      refine sSup_le ?_
      rintro _ ⟨z, rfl⟩
      exact conjugateObjective_le_pairingSub_of_memSubdifferential f hf_ne_bot hy z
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
    have hlower : (y x : EReal) ≤ f x + conjugate_function f y := by
      have hlower' : (y x : EReal) ≤ conjugate_function f y + f x := by
        exact (EReal.sub_le_iff_le_add (.inl (hf_ne_bot x)) (.inr hconj_ne_bot)).1 hterm
      simpa [add_comm] using hlower'
    have hupper : f x + conjugate_function f y ≤ (y x : EReal) := by
      have hupper' : conjugate_function f y + f x ≤ (y x : EReal) :=
        EReal.add_le_of_le_sub hobj
      simpa [add_comm] using hupper'
    exact le_antisymm hlower hupper

/-- For a proper function, Fenchel–Young equality is equivalent to subdifferential membership. -/
public theorem pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  simpa using pairing_eq_add_conjugate_iff_mem_subdifferential f hf_proper.ne_bot x y

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For proper, lower semicontinuous, convex `f`, the primal subtraction equality is equivalent
to the corresponding biconjugate subtraction equality. -/
public lemma primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    f x = (y x : EReal) - conjugate_function f y ↔
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
        (y x : EReal) - conjugate_function f y := by
  have hbiconj : biconjugate_function f x = f x := by
    simpa [biconjugate_function] using
      congrArg (fun g : E → EReal ↦ g x)
        (biconjugate_function_eq_self_of_proper_closed_convex
          f hf_proper hf_closed hf_convex)
  have hdual :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    change biconjugate_function f x = (y x : EReal) - conjugate_function f y ↔ _
    rw [biconjugate_function_apply, isMaxOn_univ_iff]
    constructor
    · intro hEq y'
      have hy' :
          ((y' x : EReal) - conjugate_function f y') ≤
            sSup (Set.range fun z : Module.Dual ℝ E ↦
              (z x : EReal) - conjugate_function f z) :=
        le_sSup (Set.mem_range_self y')
      simpa [hEq] using hy'
    · intro hmax
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨y', rfl⟩
        exact hmax y'
      · exact le_sSup (Set.mem_range_self y)
  have hprimal :
      f x = (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    rw [← hbiconj]
    exact hdual
  exact hprimal.trans hdual.symm

/-- A dual vector belongs to the subdifferential at `x` exactly when it maximizes the
Fenchel affine objective on the whole algebraic dual. -/
public theorem mem_subdifferential_iff_isMaxOn_affine_minus_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    y ∈ ∂ f(x) ↔
      IsMaxOn (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
        Set.univ y := by
  have hyx_ne_top : (y x : EReal) ≠ ⊤ := EReal.coe_ne_top (y x)
  have hconj_ne_bot : conjugate_function f y ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper y
  have hpair :
      y ∈ ∂ f(x) ↔ (y x : EReal) = f x + conjugate_function f y :=
    (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper f hf_proper x y).symm
  have hsub :
      (y x : EReal) = f x + conjugate_function f y ↔
        f x = (y x : EReal) - conjugate_function f y :=
    eq_add_iff_left_eq_sub_of_ne_bot (hf_proper.ne_bot x) hconj_ne_bot hyx_ne_top
  have hmax :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    change biconjugate_function f x =
      (y x : EReal) - conjugate_function f y ↔ _
    rw [biconjugate_function_apply, isMaxOn_univ_iff]
    constructor
    · intro hEq y'
      have hy' :
          ((y' x : EReal) - conjugate_function f y') ≤
            sSup (Set.range fun z : Module.Dual ℝ E ↦
              (z x : EReal) - conjugate_function f z) :=
        le_sSup (Set.mem_range_self y')
      simpa [hEq] using hy'
    · intro hmax
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨y', rfl⟩
        exact hmax y'
      · exact le_sSup (Set.mem_range_self y)
  exact hpair.trans <| hsub.trans <|
    (primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
      f hf_proper hf_closed hf_convex x y).trans hmax

/-- Properness and convexity ensure that the biconjugate value at `x` is not `⊥`. -/
public lemma biconjugateValue_ne_bot_of_proper_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (x : E) :
    conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥ := by
  rcases exists_subdifferentiable_point_in_effective_domain_of_proper_convex
      f hf_proper hf_convex with ⟨x₀, hx₀, hx₀_sub⟩
  rcases hx₀_sub with ⟨g, hg⟩
  have hpair : (g x₀ : EReal) = f x₀ + conjugate_function f g :=
    (pairing_eq_add_conjugate_iff_mem_subdifferential f hf_proper.ne_bot x₀ g).2 hg
  have hconj_ne_bot : conjugate_function f g ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper g
  have hconj_eq : conjugate_function f g = (g x₀ : EReal) - f x₀ := by
    exact
      (eq_add_iff_left_eq_sub_of_ne_bot
        hconj_ne_bot (hf_proper.ne_bot x₀) (EReal.coe_ne_top (g x₀))).1 <| by
          simpa [add_comm] using hpair
  have hfx_top : f x₀ ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx₀)
  lift f x₀ to ℝ using ⟨hfx_top, hf_proper.ne_bot x₀⟩ with fx hfx
  have hconj_eq' : conjugate_function f g = ((g x₀ - fx : ℝ) : EReal) := by
    simpa [hfx, EReal.coe_sub] using hconj_eq
  have hconj_lt_top : conjugate_function f g < ⊤ := by
    rw [hconj_eq']
    exact EReal.coe_lt_top (g x₀ - fx)
  lift conjugate_function f g to ℝ using
      ⟨lt_top_iff_ne_top.mp hconj_lt_top, hconj_ne_bot⟩ with cg hcg
  have hterm_ne_bot : ((g x : EReal) - conjugate_function f g) ≠ ⊥ := by
    rw [← hcg]
    simpa [EReal.coe_sub] using EReal.coe_ne_bot (g x - cg)
  have hterm_le :
      ((g x : EReal) - conjugate_function f g) ≤
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) := by
    change ((g x : EReal) - conjugate_function f g) ≤ biconjugate_function f x
    rw [biconjugate_function_apply]
    exact le_sSup (Set.mem_range_self g)
  exact bot_lt_iff_ne_bot.mp
    ((bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hterm_le)

/-- Under properness, closedness, and convexity, primal Fenchel–Young equality is equivalent to
the corresponding equality for the conjugate and biconjugate. -/
public lemma primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      (y x : EReal) = conjugate_function f y +
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) := by
  have hyx_ne_top : (y x : EReal) ≠ ⊤ := EReal.coe_ne_top (y x)
  have hfy_ne_bot : conjugate_function f y ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper y
  have hbiconj_ne_bot :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥ :=
    biconjugateValue_ne_bot_of_proper_convex f hf_proper hf_convex x
  have hprimal_add :
      (y x : EReal) = f x + conjugate_function f y ↔
        f x = (y x : EReal) - conjugate_function f y :=
    eq_add_iff_left_eq_sub_of_ne_bot (hf_proper.ne_bot x) hfy_ne_bot hyx_ne_top
  have hdual_add :
      (y x : EReal) = conjugate_function f y +
          conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y := by
    simpa [add_comm] using
      (eq_add_iff_left_eq_sub_of_ne_bot hbiconj_ne_bot hfy_ne_bot hyx_ne_top)
  exact hprimal_add.trans <| (primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
    f hf_proper hf_closed hf_convex x y).trans hdual_add.symm

omit [FiniteDimensional ℝ E] in
/-- The conjugate-side Fenchel–Young equality is equivalent to evaluation membership in the
subdifferential of the conjugate. -/
public lemma conjugatePairingEq_iff_eval_mem_subdifferential
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = conjugate_function f y +
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  let g : Module.Dual ℝ E → EReal := conjugate_function f
  have hg_ne_bot : ∀ z : Module.Dual ℝ E, g z ≠ ⊥ := fun z ↦
    conjugateFunctionNeBot_ofProper f hf_proper z
  simpa [g, add_comm] using
    (pairing_eq_add_conjugate_iff_mem_subdifferential
      g hg_ne_bot y (Module.Dual.eval ℝ E x))

/-- Under properness, lower semicontinuity, and convexity, primal Fenchel–Young equality is
equivalent to evaluation membership in the subdifferential of the conjugate. -/
public theorem pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  exact
    (primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex
      f hf_proper hf_closed hf_convex x y).trans
      (conjugatePairingEq_iff_eval_mem_subdifferential f hf_proper x y)

end
