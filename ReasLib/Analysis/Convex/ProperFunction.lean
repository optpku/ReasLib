/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.Function
public import ReasLib.Set.Indicator

/-!
# Proper extended-real functions

An `EReal`-valued function is proper when it avoids negative infinity
and has a nonempty effective domain. For functions valued in
`WithTop ℝ`, properness requires a finite value somewhere. A
zero-or-infinity indicator is proper exactly when its set is nonempty.

The module also relates boundedness below to real lower bounds for
proper `WithTop ℝ` objectives and gives a criterion for preserving
properness by precomposition.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 2.
-/

@[expose] public section

universe u v

namespace WithTop

/-- A real objective allowing `⊤` is proper if it is finite at some point. -/
def IsProper {α : Type u} (objective : α → WithTop ℝ) : Prop :=
  ∃ point, objective point < ⊤

/-- Properness amounts to the objective taking a real value at some point. -/
theorem isProper_iff {α : Type u} (objective : α → WithTop ℝ) :
    IsProper objective ↔ ∃ point, ∃ value : ℝ, objective point = (value : WithTop ℝ) := by
  unfold IsProper
  constructor
  · -- A value below `⊤` is the coercion of a real number.
    rintro ⟨point, hpoint⟩
    obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hpoint)
    exact ⟨point, value, hvalue.symm⟩
  · -- The same point witnesses properness since every real value is below `⊤`.
    rintro ⟨point, value, hvalue⟩
    refine ⟨point, ?_⟩
    rw [hvalue]
    exact WithTop.coe_lt_top value

/-- A proper function bounded below in `WithTop ℝ`
has a real lower bound. -/
theorem IsProper.exists_real_lower_bound {E : Type*} {σ : E → WithTop ℝ}
    (hProper : WithTop.IsProper σ) (hBounded : BddBelow (Set.range σ)) :
    ∃ b : ℝ, ∀ u, (b : WithTop ℝ) ≤ σ u := by
  -- The lower bound lies below a finite function value, so it cannot be `⊤`.
  obtain ⟨w, r, hw⟩ := (WithTop.isProper_iff σ).mp hProper
  obtain ⟨lower, hlower⟩ := hBounded
  have hlt : lower < ⊤ := calc
    lower ≤ σ w := hlower (Set.mem_range_self w)
    _ < ⊤ := hw.symm ▸ WithTop.coe_lt_top r
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  refine ⟨b, fun u ↦ ?_⟩
  rw [hb]
  exact hlower (Set.mem_range_self u)

end WithTop

/-- The zero-or-top indicator of a set is proper exactly when the set is nonempty. -/
theorem Set.isProper_indicatorTop_iff {E : Type*} {X : Set E} :
    WithTop.IsProper X.indicatorTop ↔ X.Nonempty := by
  -- The points with finite indicator value are precisely the feasible points.
  rw [WithTop.IsProper]
  constructor
  · rintro ⟨point, hFinite⟩
    refine ⟨point, ?_⟩
    by_contra hOutside
    rw [X.indicatorTop_of_notMem point hOutside] at hFinite
    exact (lt_irrefl _) hFinite
  · rintro ⟨point, hInside⟩
    refine ⟨point, ?_⟩
    rw [X.indicatorTop_of_mem point hInside]
    exact WithTop.coe_lt_top (0 : ℝ)

variable {E : Type u}

/-- A proper extended-real-valued function never takes the value `-∞` and has nonempty effective
domain. -/
class IsProperExtendedRealFunction (f : E → EReal) : Prop where
  ne_bot : ∀ x, f x ≠ ⊥
  effective_domain_nonempty : (effective_domain f).Nonempty

/-- Properness is exactly avoidance of bottom and nonemptiness of the effective domain. -/
theorem isProperExtendedRealFunction_iff (f : E → EReal) :
    IsProperExtendedRealFunction f ↔
      (∀ x, f x ≠ ⊥) ∧ (effective_domain f).Nonempty := by
  constructor
  · intro h
    exact ⟨h.ne_bot, h.effective_domain_nonempty⟩
  · rintro ⟨hbot, hdom⟩
    exact ⟨hbot, hdom⟩

/-- An extended-real-valued function is proper if and only if it never takes the value `⊥`
and agrees with a real value at some point. -/
theorem isProperExtendedRealFunction_iff_exists_real (f : E → EReal) :
    IsProperExtendedRealFunction f ↔
      (∀ x, f x ≠ ⊥) ∧ ∃ x, ∃ r : ℝ, f x = (r : EReal) := by
  rw [isProperExtendedRealFunction_iff]
  constructor
  · -- The witness avoids both infinities, so `toReal` recovers its real value.
    rintro ⟨hbot, point, hpoint⟩
    have hlt : f point < ⊤ := mem_effective_domain.mp hpoint
    exact ⟨hbot, point, (f point).toReal, (EReal.coe_toReal (ne_of_lt hlt) (hbot point)).symm⟩
  · -- Keep the global non-bottom condition and use the real witness to bound the value.
    rintro ⟨hbot, point, value, hvalue⟩
    refine ⟨hbot, point, mem_effective_domain.mpr ?_⟩
    rw [hvalue]
    exact EReal.coe_lt_top value

/-- Precomposing a proper extended-real-valued function with `g` preserves properness
when its effective domain meets the range of `g`. -/
theorem IsProperExtendedRealFunction.comp_of_nonempty_inter_range
    {H : Type u} {K : Type v} {f : K → EReal}
    (hf : IsProperExtendedRealFunction f) (g : H → K)
    (hdom : (effective_domain f ∩ Set.range g).Nonempty) :
    IsProperExtendedRealFunction (f ∘ g) := by
  -- Avoidance of bottom is inherited pointwise from `f`.
  refine ⟨fun x ↦ hf.ne_bot (g x), ?_⟩
  rcases hdom with ⟨y, hy_dom, hy_range⟩
  rcases hy_range with ⟨x, rfl⟩
  -- A preimage of the intersection point lies in the effective domain of the composition.
  exact ⟨x, (mem_effective_domain_comp_iff f g x).2 hy_dom⟩

/-- Properness is equivalent to excluding bottom from the function range and having a
nonempty effective domain. -/
theorem isProperExtendedRealFunction_iff_bot_notMem_range (f : E → EReal) :
    IsProperExtendedRealFunction f ↔
      ⊥ ∉ Set.range f ∧ (effective_domain f).Nonempty := by
  rw [isProperExtendedRealFunction_iff]
  constructor
  · rintro ⟨hbot, hdom⟩
    refine ⟨?_, hdom⟩
    rintro ⟨x, hx⟩
    exact hbot x hx
  · rintro ⟨hrange, hdom⟩
    refine ⟨?_, hdom⟩
    intro x hx
    exact hrange ⟨x, hx⟩

namespace ERealFunction

/-- A proper extended-real-valued function, packaged pointwise as an `]-∞,+∞]`-valued function. -/
noncomputable abbrev properIoi {X : Type u} (f : X → EReal)
    (hproper : IsProperExtendedRealFunction f) : X → Set.Ioi (⊥ : EReal) :=
  fun x ↦ ⟨f x, bot_lt_iff_ne_bot.mpr (hproper.ne_bot x)⟩

/-- Coercing the value of `properIoi f hproper` at `x` to `EReal` recovers `f x`. -/
@[simp] theorem properIoi_apply {X : Type u} {f : X → EReal}
    (hproper : IsProperExtendedRealFunction f) (x : X) :
    (properIoi f hproper x : EReal) = f x :=
  rfl

/-- The underlying extended-real-valued function of `properIoi f hproper` is `f`. -/
@[simp] theorem asEReal_properIoi {X : Type u} {f : X → EReal}
    (hproper : IsProperExtendedRealFunction f) : (properIoi f hproper).asEReal = f :=
  rfl

end ERealFunction

namespace Function

section

variable {E : Type u} [Nonempty E]

/-- A real-valued function, viewed in `EReal`, is proper. -/
@[instance] theorem toEReal_isProper (ω : E → ℝ) :
    IsProperExtendedRealFunction ω.toEReal := by
  refine ⟨?_, ?_⟩
  · intro x
    simp [Function.toEReal]
  · let x : E := Classical.choice inferInstance
    exact ⟨x, by simp [effective_domain, Function.toEReal]⟩


end

end Function

/-- The sum of a proper extended-real-valued function and another function is infinite
outside the effective domain of the latter. -/
lemma compositeObjective_eq_top_of_not_memEffectiveDomain {f g : E → EReal}
    (hfproper : IsProperExtendedRealFunction f)
    {y : E} (hy : y ∉ effective_domain g) :
    (fun x ↦ f x + g x) y = ⊤ := by
  have hgy : g y = ⊤ := le_antisymm le_top (le_of_not_gt hy)
  -- Once `g y = ⊤`, properness of `f` rules out the exceptional `⊥ + ⊤` case.
  change f y + g y = ⊤
  rw [hgy]
  simpa using EReal.add_top_of_ne_bot (hfproper.ne_bot y)
