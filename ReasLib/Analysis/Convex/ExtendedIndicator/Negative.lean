module

public import ReasLib.Analysis.Convex.ExtendedIndicator

@[expose] public section

variable {α : Type*}

/-- The negative indicator of a set is zero on the set and negative infinity outside it. -/
noncomputable def negIndicatorEReal (C : Set α) : α → EReal :=
  fun x => -(extendedIndicator C x)

/-- The negative indicator vanishes on the set. -/
@[simp] theorem negIndicatorEReal_of_mem {C : Set α} {x : α} (hx : x ∈ C) :
    negIndicatorEReal C x = 0 := by
  simp [negIndicatorEReal, hx]

/-- The negative indicator is negative infinity outside the set. -/
@[simp] theorem negIndicatorEReal_of_not_mem {C : Set α} {x : α} (hx : x ∉ C) :
    negIndicatorEReal C x = ⊥ := by
  simp [negIndicatorEReal, hx]

/-- The negative indicator is the pointwise negation of the extended indicator. -/
theorem negIndicatorEReal_apply (C : Set α) (x : α) :
    negIndicatorEReal C x = -(extendedIndicator C x) := rfl
