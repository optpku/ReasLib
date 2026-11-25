module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Bounds.Defs

/-- If `b` is the greatest value in the image of `s` under `f`, then `f x ≤ b`
for every `x ∈ s`. -/
public theorem IsGreatest.le_of_mem_image {α β : Type*} [LE β] {f : α → β} {s : Set α} {b : β}
    (h : IsGreatest (f '' s) b) {x : α} (hx : x ∈ s) : f x ≤ b :=
  h.2 (Set.mem_image_of_mem f hx)
