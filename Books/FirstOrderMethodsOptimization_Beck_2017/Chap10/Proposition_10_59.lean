module

public import ReasLib.Analysis.InnerProductSpace.StrongDual

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 10.59 [normalized_norm_eq_one]: the normalization of a nonzero vector has norm one. -/
#check (norm_smul_inv_norm (𝕜 := ℝ) :
    ∀ {a : E} (ha : a ≠ 0), ‖‖a‖⁻¹ • a‖ = 1)

/- Proposition 10.59 [normalized_toDualMap_mem_primalCounterparts]: the normalized vector is a
primal counterpart of its inner-product functional. -/
#check (normalized_toDualMap_mem_primalCounterparts :
    ∀ {a : E} (ha : a ≠ 0),
      (‖a‖⁻¹ • a) ∈ primalCounterparts (toDualMap ℝ E a))

/- Proposition 10.59 [normalized_inner_eq_one_of_mem_primalCounterparts]: every primal counterpart
has inner product one with the normalized vector. -/
#check (normalized_inner_eq_one_of_mem_primalCounterparts :
    ∀ {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)),
      inner ℝ (‖a‖⁻¹ • a) x = 1)

/- Proposition 10.59 [eq_normalized_of_mem_primalCounterparts_toDualMap]: every primal counterpart
equals the normalized vector. -/
#check (eq_normalized_of_mem_primalCounterparts_toDualMap :
    ∀ {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)),
      x = ‖a‖⁻¹ • a)

/- Proposition 10.59: the primal counterparts of the inner-product functional of a nonzero vector
form the singleton containing its normalization. -/
#check (primalCounterparts_toDualMap_eq_singleton_normalized :
    ∀ {a : E} (ha : a ≠ 0),
      primalCounterparts (toDualMap ℝ E a) = ({‖a‖⁻¹ • a} : Set E))

end
