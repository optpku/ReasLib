module

public import ReasLib.Analysis.Optimization.Coercive

universe u

variable {E : Type u} [NormedAddCommGroup E] [ProperSpace E]

/- Theorem 2.5: a proper closed coercive extended-real-valued function, equivalently here a lower
semicontinuous coercive function, attains its minimum on every closed set `S` meeting its
effective domain. -/
#check (_root_.attains_min_on_closed_set_of_coercive :
  ∀ (f : E → EReal) {S : Set E}, LowerSemicontinuous f →
    IsCoerciveExtendedRealFunction f → IsClosed S →
    (S ∩ effective_domain f).Nonempty → ∃ x ∈ S, IsMinOn f S x)
