module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Existence

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/- Theorem 6.4: a lower semicontinuous function has a lower semicontinuous proximal objective. -/
#check (_root_.lowerSemicontinuous_proximal_objective :
  ∀ {f : E → EReal}, (hf_closed : LowerSemicontinuous f) → (x : E) →
    LowerSemicontinuous (proximal_objective f x))

variable [ProperSpace E]

/- Theorem 6.4: lower semicontinuity and coercivity of the proximal objective imply
nonemptiness of the proximal set. -/
#check (_root_.prox_nonempty_of_closed_and_proximal_objective_coercive :
  ∀ (f : E → EReal), (hf_closed : LowerSemicontinuous f) → (x : E) →
    (hcoercive : IsCoerciveExtendedRealFunction (proximal_objective f x)) →
    (prox[f] x).Nonempty)

end
