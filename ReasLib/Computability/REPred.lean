module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE

@[expose] public section

namespace Hilbert10

/-- Recursive enumerability transfers backwards along a many-one reduction. -/
theorem REPred.of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop}
    {q : β → Prop} (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, hfp⟩ := h
  refine (Partrec.comp hq hf).of_eq fun a => ?_
  rw [propext (hfp a)]

end Hilbert10
