module

public import ReasLib.Analysis.Order.CoordinateBox

@[expose] public section

section

variable {ι : Type*}

/- Definition 1.24: the coordinate box `Box[ℓ,u]` in `ι → ℝ` with extended-real lower and upper
bounds. -/
#check (box : (ι → EReal) → (ι → EReal) → Set (ι → ℝ))

/- Definition 1.24: a point lies in `Box[ℓ,u]` exactly when each coordinate lies between the
corresponding extended-real lower and upper bounds. -/
#check (mem_box_iff : ∀ {ℓ u : ι → EReal} {x : ι → ℝ}, x ∈ Box[ℓ,u] ↔ ∀ i,
    ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i)

/- Definition 1.24: the coordinate box `Box[ℓ,u]` is closed in the product coordinate space
`ι → ℝ`. -/
#check (isClosed_box : ∀ (ℓ u : ι → EReal), IsClosed (Box[ℓ,u] : Set (ι → ℝ)))

/- Definition 1.24: with real endpoints, `Box[ℓ,u]` agrees with the pointwise interval
`Set.Icc ℓ u`. -/
#check (box_eq_Icc : ∀ (ℓ u : ι → ℝ),
    Box[(fun i ↦ (ℓ i : EReal)), fun i ↦ (u i : EReal)] = Set.Icc ℓ u)

end

end
