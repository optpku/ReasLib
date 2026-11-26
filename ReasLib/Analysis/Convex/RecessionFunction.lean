module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Data.EReal.Operations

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

end ERealFunction
