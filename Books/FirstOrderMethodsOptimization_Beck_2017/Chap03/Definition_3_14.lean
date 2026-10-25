module

public import ReasLib.Optimization.Applications.FermatWeber

open scoped BigOperators

section

variable {m : ℕ} {α : Type*}
variable [PseudoMetricSpace α]

#check (fermatWeberObjective : (Fin m → ℝ) → (Fin m → α) → α → ℝ)

/- Definition 3.14: evaluating the Fermat-Weber objective gives the weighted sum of distances
to the indexed sites. Positive weights are unnecessary for defining or evaluating this sum. -/
#check (fermatWeberObjective_apply : ∀ (ω : Fin m → ℝ) (a : Fin m → α) (x : α),
  fermatWeberObjective ω a x = ∑ i, ω i * dist x (a i))

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

#check (fermatWeberObjective_apply_eq_sum_norm :
  ∀ (ω : Fin m → ℝ) (a : Fin m → E) (x : E),
    fermatWeberObjective ω a x = ∑ i, ω i * ‖x - a i‖)

end SeminormedAddCommGroup

section Real

#check (fermatWeberObjective_one_apply_eq_sum_abs : ∀ (a : Fin m → ℝ) (x : ℝ),
  fermatWeberObjective (fun _ : Fin m ↦ (1 : ℝ)) a x = ∑ i, |x - a i|)

end Real

end
