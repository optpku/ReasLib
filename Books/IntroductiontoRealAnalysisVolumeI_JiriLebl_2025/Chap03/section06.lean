module
public import ReasLib.Topology.Order.Monotone
public import ReasLib.Topology.Order.Counterexamples

@[expose] public section

open Filter
open BigOperators
open scoped BigOperators

section Chap03
section Section06

/-- Definition 3.6.1: Let `S ⊆ ℝ`. A function `f : ℝ → ℝ` is increasing
(`resp.` strictly increasing) on `S` if `x < y` with `x, y ∈ S` implies
`f x ≤ f y` (`resp.` `f x < f y`). It is decreasing (`resp.` strictly
decreasing) when the inequalities for `f` are reversed. A function that is
either increasing or decreasing on `S` is called monotone on `S`, and if it
is strictly increasing or strictly decreasing on `S`, it is called strictly
monotone on `S`. -/
def increasingOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x ≤ f y

def strictlyIncreasingOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x < f y

def decreasingOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f y ≤ f x

def strictlyDecreasingOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f y < f x

def monotoneOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  increasingOn f S ∨ decreasingOn f S

def strictlyMonotoneOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  strictlyIncreasingOn f S ∨ strictlyDecreasingOn f S

lemma increasingOn_iff_monotoneOn_real {f : ℝ → ℝ} {S : Set ℝ} :
    increasingOn f S ↔ MonotoneOn f S := by
  constructor
  · intro h x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact h hx hy hlt
    · exact le_rfl
  · intro h x y hx hy hxy
    exact h hx hy (le_of_lt hxy)

lemma strictlyIncreasingOn_iff_strictMonoOn_real {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyIncreasingOn f S ↔ StrictMonoOn f S := by
  constructor
  · intro h x hx y hy hxy
    exact h hx hy hxy
  · intro h x y hx hy hxy
    exact h hx hy hxy

lemma decreasingOn_iff_antitoneOn_real {f : ℝ → ℝ} {S : Set ℝ} :
    decreasingOn f S ↔ AntitoneOn f S := by
  constructor
  · intro h x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact h hx hy hlt
    · exact le_rfl
  · intro h x y hx hy hxy
    exact h hx hy (le_of_lt hxy)

lemma strictlyDecreasingOn_iff_strictAntiOn_real {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyDecreasingOn f S ↔ StrictAntiOn f S := by
  constructor
  · intro h x hx y hy hxy
    exact h hx hy hxy
  · intro h x y hx hy hxy
    exact h hx hy hxy

lemma monotoneOn_iff_monotoneOrAntitone {f : ℝ → ℝ} {S : Set ℝ} :
    monotoneOn f S ↔ MonotoneOn f S ∨ AntitoneOn f S := by
  constructor
  · intro h
    rcases h with h | h
    · left
      exact (increasingOn_iff_monotoneOn_real).1 h
    · right
      exact (decreasingOn_iff_antitoneOn_real).1 h
  · intro h
    rcases h with h | h
    · left
      exact (increasingOn_iff_monotoneOn_real).2 h
    · right
      exact (decreasingOn_iff_antitoneOn_real).2 h

lemma strictlyMonotoneOn_iff_strictMonoOrStrictAnti {f : ℝ → ℝ} {S : Set ℝ} :
    strictlyMonotoneOn f S ↔ StrictMonoOn f S ∨ StrictAntiOn f S := by
  constructor
  · intro h
    rcases h with h | h
    · left
      exact (strictlyIncreasingOn_iff_strictMonoOn_real).1 h
    · right
      exact (strictlyDecreasingOn_iff_strictAntiOn_real).1 h
  · intro h
    rcases h with h | h
    · left
      exact (strictlyIncreasingOn_iff_strictMonoOn_real).2 h
    · right
      exact (strictlyDecreasingOn_iff_strictAntiOn_real).2 h

/- A technical lemma: if `f` is monotone on `S`, then the left limit along
`S ∩ (-∞, c)` converges to the supremum of the left slice when that slice is
bounded above. -/
#check (Real.monotoneOn_left_limit_sup : ∀ {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddAbove (f '' (S ∩ Set.Iio c))),
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sSup (f '' (S ∩ Set.Iio c)))))

#check (Real.monotoneOn_left_limit_atTop : ∀ {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddAbove (f '' (S ∩ Set.Iio c))),
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop)

#check (Real.monotoneOn_right_limit_inf : ∀ {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddBelow (f '' (S ∩ Set.Ioi c))),
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sInf (f '' (S ∩ Set.Ioi c)))))

#check (Real.monotoneOn_right_limit_atBot : ∀ {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddBelow (f '' (S ∩ Set.Ioi c))),
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot)

#check (Real.monotoneOn_limit_atTop_cases : ∀ {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)),
    (BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (f '' S)))) ∧
    (¬ BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop))

#check (Real.monotoneOn_limit_atBot_cases : ∀ {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)),
    (BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (f '' S)))) ∧
    (¬ BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot))

#check (Real.antitoneOn_left_limit_inf : ∀ {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddBelow (g '' (S ∩ Set.Iio c))),
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sInf (g '' (S ∩ Set.Iio c)))))

#check (Real.antitoneOn_left_limit_atBot : ∀ {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddBelow (g '' (S ∩ Set.Iio c))),
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot)

#check (Real.antitoneOn_right_limit_sup : ∀ {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddAbove (g '' (S ∩ Set.Ioi c))),
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sSup (g '' (S ∩ Set.Ioi c)))))

#check (Real.antitoneOn_right_limit_atTop : ∀ {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddAbove (g '' (S ∩ Set.Ioi c))),
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop)

#check (Real.antitoneOn_limit_atTop_cases : ∀ {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)),
    (BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (g '' S)))) ∧
    (¬ BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot))

#check (Real.antitoneOn_limit_atBot_cases : ∀ {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)),
    (BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (g '' S)))) ∧
    (¬ BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop))

/-- Proposition 3.6.2: Let `S ⊆ ℝ`, `c ∈ ℝ`, `f : ℝ → ℝ` be increasing on `S`,
and `g : ℝ → ℝ` be decreasing on `S`. If `c` is a cluster point of
`S ∩ (-∞, c)`, then `lim_{x → c^-} f x = sup {f x | x ∈ S, x < c}` and
`lim_{x → c^-} g x = inf {g x | x ∈ S, x < c}`. If `c` is a cluster point of
`S ∩ (c, ∞)`, then `lim_{x → c^+} f x = inf {f x | x ∈ S, x > c}` and
`lim_{x → c^+} g x = sup {g x | x ∈ S, x > c}`. If `∞` is a cluster point of
`S`, then `lim_{x → ∞} f x = sup {f x | x ∈ S}` and
`lim_{x → ∞} g x = inf {g x | x ∈ S}`. If `-∞` is a cluster point of `S`, then
`lim_{x → -∞} f x = inf {f x | x ∈ S}` and
`lim_{x → -∞} g x = sup {g x | x ∈ S}`. -/
lemma proposition_3_6_2 {S : Set ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f S) (hg : AntitoneOn g S) :
    (c ∈ closure (S ∩ Set.Iio c) →
        (BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sSup (f '' (S ∩ Set.Iio c))))) ∧
        (¬ BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop) ∧
        (BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sInf (g '' (S ∩ Set.Iio c))))) ∧
        (¬ BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot)) ∧
    (c ∈ closure (S ∩ Set.Ioi c) →
        (BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sInf (f '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot) ∧
        (BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sSup (g '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop)) ∧
    (Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) →
        (BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (f '' S)))) ∧
        (¬ BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop) ∧
        (BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (g '' S)))) ∧
        (¬ BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot)) ∧
    (Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) →
        (BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (f '' S)))) ∧
        (¬ BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot) ∧
        (BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (g '' S)))) ∧
        (¬ BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop)) := by
  constructor
  · intro hc
    constructor
    · intro hB
      exact Real.monotoneOn_left_limit_sup hf hc hB
    · constructor
      · intro hUnb
        exact Real.monotoneOn_left_limit_atTop hf hc hUnb
      · constructor
        · intro hBg
          exact Real.antitoneOn_left_limit_inf hg hc hBg
        · intro hUnb
          exact Real.antitoneOn_left_limit_atBot hg hc hUnb
  · constructor
    · intro hc
      constructor
      · intro hB
        exact Real.monotoneOn_right_limit_inf hf hc hB
      · constructor
        · intro hUnb
          exact Real.monotoneOn_right_limit_atBot hf hc hUnb
        · constructor
          · intro hBg
            exact Real.antitoneOn_right_limit_sup hg hc hBg
          · intro hUnb
            exact Real.antitoneOn_right_limit_atTop hg hc hUnb
    · constructor
      · intro hS
        have hcases := Real.monotoneOn_limit_atTop_cases hf hS
        have hcases_g := Real.antitoneOn_limit_atTop_cases hg hS
        constructor
        · intro hB
          exact hcases.1 hB
        · constructor
          · intro hUnb
            exact hcases.2 hUnb
          · constructor
            · intro hBg
              exact hcases_g.1 hBg
            · intro hUnb
              exact hcases_g.2 hUnb
      · intro hS
        have hcases := Real.monotoneOn_limit_atBot_cases hf hS
        have hcases_g := Real.antitoneOn_limit_atBot_cases hg hS
        constructor
        · intro hB
          exact hcases.1 hB
        · constructor
          · intro hUnb
            exact hcases.2 hUnb
          · constructor
            · intro hBg
              exact hcases_g.1 hBg
            · intro hUnb
              exact hcases_g.2 hUnb

/- If an interval `I` contains a point strictly to the left of `c`, then `c`
is a closure point of `I ∩ (-∞, c)`. -/
#check (Set.OrdConnected.mem_closure_inter_Iio : ∀ {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hleft : ∃ x ∈ I, x < c),
    (c : ℝ) ∈ closure (I ∩ Set.Iio (c : ℝ)))

/- If an interval `I` contains a point strictly to the right of `c`, then `c`
is a closure point of `I ∩ (c, ∞)`. -/
#check (Set.OrdConnected.mem_closure_inter_Ioi : ∀ {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hright : ∃ x ∈ I, c < x),
    (c : ℝ) ∈ closure (I ∩ Set.Ioi (c : ℝ)))

/- Corollary 3.6.3: If `I ⊆ ℝ` is an interval and `f : I → ℝ` is monotone and
not constant, then the image `f(I)` is an interval if and only if `f` is
continuous. -/
#check (Real.monotone_range_ordConnected_iff_continuous : ∀ {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Monotone f) (hconst : ∃ x y : I, f x ≠ f y),
    Set.OrdConnected (Set.range f) ↔ Continuous f)

/-- Corollary 3.6.4: Let `I ⊆ ℝ` be an interval and `f : I → ℝ` be monotone. Then
`f` has at most countably many discontinuities. -/
theorem monotone_discontinuities_countable {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Monotone f) :
    Set.Countable {x : I | ¬ ContinuousAt f x} := by
  simpa using (hf.countable_not_continuousAt : Set.Countable
    {x : I | ¬ ContinuousAt f x})
/- Example 3.6.5: There exists a strictly increasing function `f : [0, 1] → ℝ`
that is bounded and has a discontinuity at each point `1 - 1/k` for
`k ∈ ℕ`. In particular, it is monotone on a compact interval with
countably many discontinuities. -/
#check (Real.exists_strictMonoOn_Icc_discontinuous_at_one_sub_inv_nat : ∃ f : ℝ → ℝ,
      StrictMonoOn f (Set.Icc 0 1) ∧
      BddBelow (f '' Set.Icc 0 1) ∧ BddAbove (f '' Set.Icc 0 1) ∧
      (∀ k : ℕ, ¬ ContinuousAt f (1 - (1 / (k.succ : ℝ)))) ∧
      Set.Countable {x : ℝ | x ∈ Set.Icc 0 1 ∧ ¬ ContinuousAt f x})

/- Proposition 3.6.6: If `I ⊆ ℝ` is an interval and `f : I → ℝ` is strictly
monotone, then the inverse `f⁻¹ : f(I) → I` is continuous. -/
#check (Real.continuous_inverse_of_strictMono :
  ∀ {I : Set ℝ}, I.OrdConnected → ∀ {f : I → ℝ} (hf : StrictMono f),
    Continuous ((StrictMono.orderIso f hf).symm))

theorem proposition_3_6_6 {I : Set ℝ} (hI : I.OrdConnected) {f : I → ℝ}
    (hf : StrictMono f) (hTop : OrderTopology ↥(Set.range f)) :
    Continuous ((StrictMono.orderIso f hf).symm) := by
  exact Real.continuous_inverse_of_strictMono hI hf

/- Example 3.6.7: The piecewise function `f : ℝ → ℝ` given by
`f x = x` for `x < 0` and `f x = x + 1` for `x ≥ 0` is not continuous at `0`,
its image of `ℝ` is `(-∞, 0) ∪ [1, ∞)`, and the inverse function
`f⁻¹ : (-∞, 0) ∪ [1, ∞) → ℝ` defined by `y` if `y < 0` and `y - 1` if `y ≥ 1`
is continuous. -/
#check (Real.jump_function_discontinuous_range_continuous_inverse : (let f : ℝ → ℝ := fun x => if x < 0 then x else x + 1
     let S : Set ℝ := {y : ℝ | y < 0 ∨ 1 ≤ y}
     let g : S → ℝ := fun y => if (y : ℝ) < 0 then (y : ℝ) else (y : ℝ) - 1
     ¬ ContinuousAt f 0 ∧ Set.image f Set.univ = S ∧ Continuous g))

end Section06
end Chap03
