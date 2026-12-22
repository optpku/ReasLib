/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.EReal.Operations

/-!
# Recession functions via translated increments

The recession function in direction `y` is the supremum of the increments
`f (x + y) - f x` over the effective domain. For functions avoiding
`-∞` with nonempty effective domain, the supremum also avoids `-∞` and
is zero at the origin. The module also defines the extended-real recession
cone as the zero sublevel set of the recession function and characterizes its
directions by nonpositive increments.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 9.
-/

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H]

/-- Subtracting a finite effective-domain value from any value of `f`
still stays strictly above `-∞`. -/
private lemma recession_increment_gt_bot
    (f : H → Set.Ioi (⊥ : EReal)) {x y : H} (hx : x ∈ effective_domain (fun x ↦ (f x : EReal))) :
    ⊥ < ((f (x + y) : EReal) - (f x : EReal)) := by
  -- The subtrahend is finite because `x` lies in the effective domain.
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effective_domain).mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hxy_bot : (f (x + y) : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f (x + y) : EReal) from (f (x + y)).2)
  by_cases hxy_top : (f (x + y) : EReal) = ⊤
  · -- If the translated value is `⊤`, then the increment is `⊤`.
    rw [hxy_top, EReal.top_sub hx_top]
    simp
  · -- Otherwise both terms are finite, so the increment is a real cast.
    rw [← EReal.coe_toReal hxy_top hxy_bot, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub]
    exact EReal.bot_lt_coe _

/-- The supremum defining the recession function is still strictly above `-∞` when the effective
domain is nonempty. -/
-- A point of the nonempty effective domain yields an increment `f (x + y) - f x`
-- strictly above bottom. The defining supremum is at least this increment.
theorem recession_sup_gt_bot (f : H → Set.Ioi (⊥ : EReal))
    (hdom : (effective_domain (fun x ↦ (f x : EReal))).Nonempty) (y : H) :
    ⊥ < sSup ((fun x : H ↦ (f (x + y) : EReal) - (f x : EReal)) '' effective_domain (fun x ↦ (f x : EReal))) := by
  rcases hdom with ⟨x, hx⟩
  -- The witness `x` contributes one increment that is already above `-∞`.
  have hinc : ⊥ < ((f (x + y) : EReal) - (f x : EReal)) :=
    recession_increment_gt_bot f hx
  have hle :
      ((f (x + y) : EReal) - (f x : EReal)) ≤
        sSup ((fun x : H ↦ (f (x + y) : EReal) - (f x : EReal)) '' effective_domain (fun x ↦ (f x : EReal))) := by
    -- Realizing one image point gives a lower bound for the defining supremum.
    exact (isLUB_sSup _).1 ⟨x, hx, rfl⟩
  -- Comparing the witness with the supremum shows that the supremum is also above `-∞`.
  exact lt_of_lt_of_le hinc hle

/-- For `f` with nonempty effective domain, the recession function sends `y` to the supremum
of the translated increments `f (x + y) - f x` over that domain. -/
noncomputable def recession (f : H → Set.Ioi (⊥ : EReal))
    (hdom : (effective_domain (fun x ↦ (f x : EReal))).Nonempty) : H → Set.Ioi (⊥ : EReal) :=
  fun y ↦
    ⟨sSup ((fun x : H ↦ (f (x + y) : EReal) - (f x : EReal)) '' effective_domain (fun x ↦ (f x : EReal))),
      by exact recession_sup_gt_bot f hdom y⟩

/-- For `f` with nonempty effective domain, the `EReal` value of its recession function at `y`
is the supremum of the translated increments `f (x + y) - f x` over that domain. -/
-- Proof sketch: unfold `recession`; the coercion to `EReal` forgets only the proof that the
-- defining supremum is strictly above `-∞`.
@[simp] theorem recession_apply (f : H → Set.Ioi (⊥ : EReal))
    (hdom : (effective_domain (fun x ↦ (f x : EReal))).Nonempty) (y : H) :
    (recession f hdom y : EReal) =
      sSup ((fun x : H ↦ (f (x + y) : EReal) - (f x : EReal)) '' effective_domain (fun x ↦ (f x : EReal))) := by
  -- Unfolding the subtype-valued definition leaves exactly the stored supremum.
  rfl

/-- The recession function of a function with nonempty effective domain vanishes at zero:
each increment `f (x + 0) - f x` on the effective domain is zero. -/
theorem recession_zero (f : H → Set.Ioi (⊥ : EReal))
    (hdom : (effectiveDomain f).Nonempty) : (recession f hdom 0 : EReal) = 0 := by
  rw [recession_apply f hdom 0]
  simp only [add_zero]
  have hself (x : H) (hx : x ∈ effectiveDomain f) :
      (f x : EReal) - (f x : EReal) = 0 :=
    EReal.sub_self (ne_of_lt (mem_effectiveDomain_iff.mp hx)) (ne_of_gt (f x).2)
  have himage :
      ((fun x : H ↦ (f x : EReal) - (f x : EReal)) ''
        effective_domain (fun x ↦ (f x : EReal))) =
        ({0} : Set EReal) := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (hself x hx)
    · intro ha
      rcases hdom with ⟨x, hx⟩
      exact ⟨x, hx, (hself x hx).trans (Set.mem_singleton_iff.mp ha).symm⟩
  rw [himage, sSup_singleton]


/-- For a function with nonempty effective domain, an extended real number bounds its recession
value at `y` exactly when it bounds every increment `f (x + y) - f x` over that domain. -/
theorem recession_le_iff
    {f : H → Set.Ioi (⊥ : EReal)} (hdom : (effectiveDomain f).Nonempty)
    {y : H} {r : EReal} :
    (recession f hdom y : EReal) ≤ r ↔
      ∀ x ∈ effectiveDomain f, (f (x + y) : EReal) - (f x : EReal) ≤ r := by
  rw [recession_apply f hdom y, sSup_le_iff]
  constructor
  · intro hs x hx
    exact hs _ ⟨x, hx, rfl⟩
  · intro hinc z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hinc x hx

/-- The recession value is the supremum of translated increments indexed by points
of the effective domain. -/
theorem recession_eq_iSup_increment
    (f : H → Set.Ioi (⊥ : EReal))
    (hdom : (effectiveDomain f).Nonempty) (y : H) :
    (recession f hdom y : EReal) =
      ⨆ x : effectiveDomain f, ((f ((x : H) + y) : EReal) - (f x : EReal)) := by
  -- Rewrite the defining `sSup` over an image as an `iSup` over the subtype of domain points.
  rw [recession_apply f hdom y]
  exact sSup_image'

end ERealFunction

/-- For an extended-real-valued function `f`, the recession function at `y` is the
supremum of the increments `f (x + y) - f x` over its effective domain. -/
noncomputable def recessionFunctionEReal {F : Type*} [AddCommGroup F] (f : F → EReal) :
    F → EReal :=
  fun y => sSup {r : EReal | ∃ x ∈ effective_domain f, r = f (x + y) - f x}

/-- The recession function is the supremum of all increments in direction `y`.
Points outside the effective domain contribute `⊥`. -/
theorem recessionFunctionEReal_eq_sSup_unrestricted {F : Type*} [AddCommGroup F]
    (f : F → EReal) (y : F) :
    recessionFunctionEReal f y = sSup {r : EReal | ∃ x, r = f (x + y) - f x} := by
  unfold recessionFunctionEReal
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, _, rfl⟩
    exact le_sSup ⟨x, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : f x = ⊤
    · rw [hx, EReal.sub_top]
      exact bot_le
    · exact le_sSup ⟨x, mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hx), rfl⟩

/-- A translation that takes a point of the effective domain outside the domain
forces the recession function to be positive infinity in that direction. -/
theorem recessionFunctionEReal_eq_top_of_exists_not_mem {F : Type*} [AddCommGroup F]
    (f : F → EReal) {y : F}
    (h : ∃ x ∈ effective_domain f, x + y ∉ effective_domain f) :
    recessionFunctionEReal f y = ⊤ := by
  obtain ⟨x, hx, hxy⟩ := h
  have hx' := ne_of_lt (mem_effective_domain.mp hx)
  have hxy' : f (x + y) = ⊤ := by
    by_contra hne
    exact hxy (mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hne))
  have hdiff : f (x + y) - f x = ⊤ := by rw [hxy', EReal.top_sub hx']
  exact top_unique (le_sSup ⟨x, hx, hdiff.symm⟩)

/-- The recession function is bounded above by `c` at `y` exactly when each
increment in direction `y` from the effective domain is at most `c`. -/
theorem recessionFunctionEReal_le_iff {F : Type*} [AddCommGroup F]
    (f : F → EReal) (y : F) (c : EReal) :
    recessionFunctionEReal f y ≤ c ↔ ∀ x ∈ effective_domain f, f (x + y) - f x ≤ c := by
  unfold recessionFunctionEReal
  rw [sSup_le_iff]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- If `f 0 = 0`, the increment from the origin bounds `f` above by its recession function. -/
theorem le_recessionFunctionEReal_of_zero {F : Type*} [AddCommGroup F]
    (f : F → EReal) (hf0 : f 0 = 0) (x : F) :
    f x ≤ recessionFunctionEReal f x := by
  have h0 : (0 : F) ∈ effective_domain f := by
    simp [mem_effective_domain, hf0]
  have h := (recessionFunctionEReal_le_iff f x _).mp le_rfl 0 h0
  simpa only [zero_add, hf0, sub_zero] using h

/-- The recession function is nonnegative if `f` is nonnegative and `f 0 = 0`. -/
theorem recessionFunctionEReal_nonneg_of_nonneg_zero {F : Type*} [AddCommGroup F]
    {f : F → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) (x : F) :
    0 ≤ recessionFunctionEReal f x :=
  (hf_nonneg x).trans (le_recessionFunctionEReal_of_zero f hf0 x)

/-- The recession cone associated to an extended-real-valued function is the
zero sublevel set of its recession function. -/
def recessionConeEReal {F : Type*} [AddCommGroup F] (f : F → EReal) : Set F :=
  {y | recessionFunctionEReal f y ≤ (0 : EReal)}

/-- A direction belongs to the recession cone exactly when all its increments
from the effective domain are nonpositive. -/
theorem mem_recessionConeEReal_iff {F : Type*} [AddCommGroup F] (g : F → EReal) (y : F) :
    y ∈ recessionConeEReal g ↔ ∀ x ∈ effective_domain g, g (x + y) - g x ≤ (0 : EReal) :=
  recessionFunctionEReal_le_iff g y 0

/-- Zero always belongs to the recession cone of an extended-real-valued function. -/
theorem recessionConeEReal_zero_mem {F : Type*} [AddCommGroup F] (f : F → EReal) :
    (0 : F) ∈ recessionConeEReal f :=
  (mem_recessionConeEReal_iff f 0).mpr fun x _ => EReal.sub_nonpos.mpr (by simp)

/-- Translating a point of the effective domain by a recession direction preserves
domain membership and weakly decreases the function value. -/
theorem recessionConeEReal_step {F : Type*} [AddCommGroup F] (g : F → EReal) {x y : F}
    (hy : y ∈ recessionConeEReal g) (hx : x ∈ effective_domain g) :
    g (x + y) ≤ g x ∧ x + y ∈ effective_domain g := by
  have hle := EReal.sub_nonpos.mp ((mem_recessionConeEReal_iff g y).mp hy x hx)
  exact ⟨hle, lt_of_le_of_lt hle hx⟩

/-- An additive equivalence transports recession membership to the function composed with
its inverse. -/
theorem mem_recessionConeEReal_iff_addEquiv
    {E₁ F₁ : Type*} [AddCommGroup E₁] [AddCommGroup F₁]
    (e : E₁ ≃+ F₁) (g : E₁ → EReal) (y : E₁) :
    y ∈ recessionConeEReal (F := E₁) g ↔
      e y ∈ recessionConeEReal (F := F₁) (fun z : F₁ => g (e.symm z)) := by
  constructor
  · intro hy
    refine (mem_recessionConeEReal_iff (fun z => g (e.symm z)) (e y)).2 ?_
    intro z hz
    have hy' := (mem_recessionConeEReal_iff g y).1 hy (e.symm z) hz
    simpa only [map_add, e.symm_apply_apply] using hy'
  · intro hy
    refine (mem_recessionConeEReal_iff g y).2 ?_
    intro x hx
    have hx' : e x ∈ effective_domain (fun z => g (e.symm z)) := by
      simpa only [mem_effective_domain, e.symm_apply_apply] using hx
    have hy' := (mem_recessionConeEReal_iff (fun z => g (e.symm z)) (e y)).1 hy (e x) hx'
    simpa only [map_add, e.symm_apply_apply] using hy'

/-- Under an additive equivalence, the image of the recession cone is the recession cone
of the function composed with the inverse equivalence. -/
theorem recessionConeEReal_image_addEquiv
    {E₁ F₁ : Type*} [AddCommGroup E₁] [AddCommGroup F₁]
    (e : E₁ ≃+ F₁) (g : E₁ → EReal) :
    e '' recessionConeEReal (F := E₁) g =
      recessionConeEReal (F := F₁) (fun z : F₁ => g (e.symm z)) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_recessionConeEReal_iff_addEquiv
      e g y).1 hy
  · intro hz
    refine ⟨e.symm z, ?_, by simp⟩
    have hz' :
        z ∈ recessionConeEReal (F := F₁) (fun z : F₁ => g (e.symm z)) := by
      simpa using hz
    -- Apply the transport lemma to `e.symm` and simplify.
    simpa using
      (mem_recessionConeEReal_iff_addEquiv
        e.symm (fun z : F₁ => g (e.symm z)) z).1 hz'

/-- A recession direction `y` satisfies `g y ≤ g 0` when zero belongs to the effective domain. -/
theorem le_at_zero_of_mem_recessionConeEReal {F : Type*} [AddCommGroup F] (g : F → EReal)
    {y : F} (hy : y ∈ recessionConeEReal (F := F) g) (h0dom : (0 : F) ∈ effective_domain g) :
    g y ≤ g 0 := by
  simpa only [zero_add] using (recessionConeEReal_step g hy h0dom).1

/-- Recession directions of a subadditive function with `g 0 = 0` are exactly its zero sublevel. -/
theorem recessionConeEReal_eq_zeroSublevel_of_subadd {F : Type*} [AddCommGroup F]
    (g : F → EReal) (hg0 : g 0 = 0) (hg_subadd : ∀ x y, g (x + y) ≤ g x + g y) :
    recessionConeEReal (F := F) g = {y : F | g y ≤ (0 : EReal)} := by
  classical
  ext y
  constructor
  · intro hy
    have h0dom : (0 : F) ∈ effective_domain g := by
      simp [mem_effective_domain, hg0]
    simpa only [Set.mem_ofPred_eq, hg0] using
      (le_at_zero_of_mem_recessionConeEReal g hy h0dom)
  · intro hy
    refine (mem_recessionConeEReal_iff g y).2 ?_
    intro x hx
    have hxy : g (x + y) ≤ g x + g y := hg_subadd x y
    have hxy' : g x + g y ≤ g x + (0 : EReal) := by
      -- `g y ≤ 0` implies `g x + g y ≤ g x + 0`.
      simpa [add_comm, add_left_comm, add_assoc] using (add_le_add_right hy (g x))
    have hxy'' : g (x + y) ≤ g x + (0 : EReal) := hxy.trans hxy'
    have hle : g (x + y) ≤ g x := by simpa using hxy''
    exact (EReal.sub_nonpos).2 hle
