module

public import ReasLib.Analysis.MetricSpace.Fejer

@[expose] public section

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- Definition 8.15: a sequence is Fejér monotone with respect to a set when its distance to
each point of the set does not increase from one iterate to the next. -/
#check (IsFejerMonotoneWithRespectTo : (ℕ → α) → Set α → Prop)

/- Definition 8.15: equivalently, every distance profile to a point of the set is antitone. -/
#check (isFejerMonotoneWithRespectTo_iff_antitone_dist :
    ∀ (x : ℕ → α) (S : Set α),
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y))

end
