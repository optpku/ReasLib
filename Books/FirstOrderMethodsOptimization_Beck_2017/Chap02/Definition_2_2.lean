module

public import ReasLib.Analysis.Convex.ExtendedIndicator

@[expose] public section

universe u

variable {α : Type u}

section

variable [TopologicalSpace α]

/- Definition 2.2: the textbook notion of a closed extended-real-valued function is the
canonical predicate `LowerSemicontinuous`; for `EReal`-valued functions, mathlib identifies this
with closedness of the epigraph. -/
#check (_root_.LowerSemicontinuous : (α → EReal) → Prop)

/- Closed epigraphs are the canonical source-facing characterization of lower semicontinuity for
`EReal`-valued functions. -/
#check (_root_.lowerSemicontinuous_iff_isClosed_epigraph :
  ∀ {f : α → EReal},
    LowerSemicontinuous f ↔ IsClosed {p : α × EReal | f p.1 ≤ p.2})

end

#check (_root_.extendedIndicator : Set α → α → EReal)

#check (_root_.extendedIndicator_of_mem :
  ∀ {C : Set α} {x : α}, x ∈ C → (δ_ C) x = 0)

#check (_root_.extendedIndicator_of_not_mem :
  ∀ {C : Set α} {x : α}, x ∉ C → (δ_ C) x = ⊤)

#check (_root_.extendedIndicator_eq_indicator_compl :
  ∀ (C : Set α), δ_ C = Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal)))

#check (_root_.effective_domain_extendedIndicator :
  ∀ (C : Set α), effective_domain (δ_ C) = C)

#check (_root_.mem_effective_domain_extendedIndicator :
  ∀ {C : Set α} {x : α}, x ∈ effective_domain (δ_ C) ↔ x ∈ C)

section

variable [TopologicalSpace α]

#check (_root_.extendedIndicator_lowerSemicontinuous_iff_isClosed :
  ∀ (C : Set α), LowerSemicontinuous (δ_ C) ↔ IsClosed C)

#check (_root_.IsClosed.lowerSemicontinuous_extendedIndicator :
  ∀ {C : Set α}, IsClosed C → LowerSemicontinuous (δ_ C))

end
