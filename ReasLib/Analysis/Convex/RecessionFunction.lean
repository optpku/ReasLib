/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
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
