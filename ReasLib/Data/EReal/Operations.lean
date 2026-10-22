module

public import Mathlib.Data.EReal.Operations

@[expose] public section

/-- For non-bottom `a` and `b` and non-top `c`, `c = a + b` is equivalent to `a = c - b`. -/
public lemma eq_add_iff_left_eq_sub_of_ne_bot
    {a b c : EReal} (ha_ne_bot : a ≠ ⊥) (hb_ne_bot : b ≠ ⊥) (hc_ne_top : c ≠ ⊤) :
    c = a + b ↔ a = c - b := by
  constructor
  · intro hEq
    refine le_antisymm ?_ ?_
    · exact
        (EReal.le_sub_iff_add_le (a := a) (b := b) (c := c)
          (.inl hb_ne_bot) (.inr hc_ne_top)).2 hEq.ge
    · exact
        (EReal.sub_le_iff_le_add (a := c) (b := b) (c := a)
          (.inl hb_ne_bot) (.inr ha_ne_bot)).2 hEq.le
  · intro hEq
    refine le_antisymm ?_ ?_
    · exact
        (EReal.sub_le_iff_le_add (a := c) (b := b) (c := a)
          (.inl hb_ne_bot) (.inr ha_ne_bot)).1 hEq.ge
    · exact
        (EReal.add_le_of_le_sub (a := a) (b := c) (c := b) hEq.le)

end
