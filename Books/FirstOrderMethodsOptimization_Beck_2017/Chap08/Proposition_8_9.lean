module

public import ReasLib.Data.NNReal.FiniteSum

@[expose] public section

open scoped BigOperators

/- Helper for Proposition 8.9: the finite maximum of a nonnegative family is bounded by its sum. -/
#check (NNReal.sup'_le_sum_univ :
  ∀ {m : ℕ} [NeZero m] (a : Fin m → NNReal),
    Finset.univ.sup' Finset.univ_nonempty a ≤ ∑ i, a i)

/- Helper for Proposition 8.9: the sum of a finite nonnegative family is at most its cardinality
times its maximum. -/
#check (NNReal.sum_le_card_nsmul_sup'_univ :
  ∀ {m : ℕ} [NeZero m] (a : Fin m → NNReal),
    ∑ i, a i ≤
      ((Finset.univ : Finset (Fin m)).card : ℕ) •
        Finset.univ.sup' Finset.univ_nonempty a)

/- Proposition 8.9: for `m` nonnegative numbers with positive maximum, the ratio
`β = (∑ i, α_i) / max_i α_i` lies between `1` and `m`. -/
#check (NNReal.sum_div_max_mem_Icc :
  ∀ {m : ℕ} [NeZero m] (a : Fin m → NNReal)
    (hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty a),
    (∑ i, a i) / (Finset.univ.sup' Finset.univ_nonempty a) ∈ Set.Icc (1 : NNReal) m)

end
