module
public import ReasLib.Topology.Order.LimitAtInfinity
public import ReasLib.Analysis.SpecificLimits.Real
public import ReasLib.Analysis.SpecialFunctions.Trigonometric

@[expose] public section

open Filter

section Chap03
section Section05

/- Definition 3.5.1. `∞` is a cluster point of `S ⊆ ℝ` if for every real `M` there exists
`x ∈ S` with `x ≥ M`; similarly `-∞` is a cluster point if for every `M` there is `x ∈ S` with
`x ≤ M`. For a function `f : S → ℝ` with `∞` (resp. `-∞`) a cluster point of `S`, the limit
`lim_{x → ∞} f = L` (resp. `lim_{x → -∞} f = L`) means that for every `ε > 0` there exists
`M ∈ ℝ` such that for all `x ∈ S` with `x ≥ M` (resp. `x ≤ M`) one has `|f x - L| < ε`.
The cofinality equation is `IsCofinal S ↔ ∀ M : ℝ, ∃ x ∈ S, M ≤ x`. -/
#check (IsCofinal : Set ℝ → Prop)

/- Definition 3.5.1. `-∞` is a cluster point of `S ⊆ ℝ` if every real bound is exceeded below
by some `x ∈ S`. The coinitiality equation is
`IsCoinitial S ↔ ∀ M : ℝ, ∃ x ∈ S, x ≤ M`. -/
#check (IsCoinitial : Set ℝ → Prop)

/- book_clusterPoint_atTop_iff_not_bddAbove. The book notion that `∞` is a cluster point of a
subset of `ℝ` is equivalent to the set being unbounded above. The canonical equivalence below
has the same meaning with its two sides reversed. -/
#check (not_bddAbove_iff_isCofinal : ∀ {S : Set ℝ}, ¬ BddAbove S ↔ IsCofinal S)

/- book_clusterPoint_atBot_iff_not_bddBelow. The book notion that `-∞` is a cluster point of a
subset of `ℝ` is equivalent to the set being unbounded below. Specializing the canonical theorem
to the order dual gives `¬ BddBelow S ↔ IsCoinitial S`, the original equivalence with its sides
reversed. -/
#check (not_bddAbove_iff_isCofinal (α := ℝᵒᵈ) :
    ∀ {S : Set ℝ}, ¬ BddBelow S ↔ IsCoinitial S)

/-- Definition 3.5.1. A function `f : S → ℝ` converges to `L` as `x → ∞` if for every `ε > 0`
there exists `M ∈ ℝ` such that whenever `x ∈ S` satisfies `x ≥ M`, then `|f x - L| < ε`. -/
def book_tendsto_atTop (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε

/-- Definition 3.5.1. A function `f : S → ℝ` converges to `L` as `x → -∞` if for every `ε > 0`
there exists `M ∈ ℝ` such that whenever `x ∈ S` satisfies `x ≤ M`, then `|f x - L| < ε`. -/
def book_tendsto_atBot (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L| < ε

/- book_tendsto_atTop_iff_tendsto. Assuming `∞` is a cluster point of `S`, the book limit at `∞`
coincides with the standard `Tendsto` formulation along `Filter.atTop` for functions on the
subtype domain. -/
#check (Real.tendsto_subtype_atTop_iff :
    ∀ {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : IsCofinal S),
    book_tendsto_atTop S f L ↔ Tendsto f atTop (nhds L))

/- book_tendsto_atBot_iff_tendsto. The book limit at `-∞` coincides with the standard `Tendsto`
formulation along `Filter.atBot` for functions on the subtype domain. -/
#check (Real.tendsto_subtype_atBot_iff :
    ∀ {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : IsCoinitial S),
    book_tendsto_atBot S f L ↔ Tendsto f atBot (nhds L))

/- Proposition 3.5.2. If a function has a limit at `∞` (resp. `-∞`) in the sense above, that
limit value is unique. -/
#check (Real.tendsto_subtype_atTop_unique :
    ∀ {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : IsCofinal S)
    (h₁ : book_tendsto_atTop S f L₁) (h₂ : book_tendsto_atTop S f L₂), L₁ = L₂)

/- Proposition 3.5.2. If a function has a limit at `-∞` in the sense above, that limit value is
unique. -/
#check (Real.tendsto_subtype_atBot_unique :
    ∀ {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : IsCoinitial S)
    (h₁ : book_tendsto_atBot S f L₁) (h₂ : book_tendsto_atBot S f L₂), L₁ = L₂)

/- Example 3.5.3. The function `f x = 1 / (|x| + 1)` satisfies
`lim_{x → ∞} f x = 0` and `lim_{x → -∞} f x = 0`. -/
#check (Real.tendsto_one_div_abs_add_one :
    Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atTop (nhds 0) ∧
      Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atBot (nhds 0))

/- Example 3.5.4. For `f x = sin (π x)`, the limit `lim_{x → ∞} f x` does not exist, while the
sequence limit `lim_{n → ∞} sin (π n)` equals `0`; this illustrates the distinction between limits
of continuous variables and limits of sequences. -/
#check (Real.not_exists_tendsto_sin_pi_mul_atTop :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (Real.pi * x)) atTop (nhds L))

/- Example 3.5.4. The sequence `sin (π n)` converges to `0` as `n → ∞`. -/
#check (Real.tendsto_sin_pi_mul_nat :
    Tendsto (fun n : ℕ => Real.sin (Real.pi * n)) atTop (nhds 0))

/- Lemma 3.5.5. If `f : S → ℝ`, `∞` is a cluster point of `S ⊆ ℝ`, and `L ∈ ℝ`, then
`lim_{x → ∞} f x = L` if and only if for every sequence `xₙ ∈ S` with `xₙ → ∞` one has
`lim_{n → ∞} f (xₙ) = L`. -/
#check (Real.tendsto_subtype_atTop_iff_seq_tendsto :
    ∀ {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (_hS : IsCofinal S),
    book_tendsto_atTop S f L ↔
      ∀ x : ℕ → S, Tendsto (fun n => (x n : ℝ)) atTop atTop →
        Tendsto (fun n => f (x n)) atTop (nhds L))

/-- Definition 3.5.6. If `S ⊆ ℝ` has `∞` as a cluster point, a function `f : S → ℝ` is said to
diverge to `∞` as `x → ∞` provided that for every real bound `N` there is some `M` such that
whenever `x ∈ S` with `x ≥ M`, we have `f x > N`; this is written as `lim_{x → ∞} f x = ∞`. -/
def book_tendsto_atTop_top (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ N : ℝ, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → N < f x

/- book_tendsto_atTop_top_iff_tendsto. The book notion that a function diverges to `∞` agrees
with the standard `Tendsto` formulation to the filter `atTop` on `ℝ`. -/
#check (Real.tendsto_subtype_atTop_atTop_iff :
    ∀ {S : Set ℝ} {f : S → ℝ}
    (hS : IsCofinal S),
    book_tendsto_atTop_top S f ↔ Tendsto f atTop (atTop : Filter ℝ))

/- Example 3.5.7. The limit of `(1 + x^2) / (1 + x)` as `x → ∞` diverges to `∞`. -/
#check (Real.tendsto_one_add_sq_div_one_add_atTop :
    Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + x)) atTop (atTop : Filter ℝ))

/-- Proposition 3.5.8. Let `f : A → B` and `g : B → ℝ` with `A, B ⊆ ℝ`, where `a` is a cluster
point of `A` and `b` is a cluster point of `B`. Assume `lim_{x → a} f x = b` and
`lim_{y → b} g y = c` for some `c ∈ ℝ ∪ {±∞}`; if moreover `b ∈ B`, suppose `g b = c`. Then
`lim_{x → a} g (f x) = c`. -/
lemma proposition_3_5_8 {A B : Set ℝ} {f : ℝ → ℝ} {g : ℝ → EReal}
    {a b : ℝ} {c : EReal}
    (_ha : ClusterPt a (Filter.principal A)) (_hb : ClusterPt b (Filter.principal B))
    (hf_map : Set.MapsTo f A B)
    (hf : Tendsto f (nhdsWithin a A) (nhds b))
    (hg : Tendsto g (nhdsWithin b B) (nhds c))
    (_hbmem : b ∈ B → g b = c) :
    Tendsto (fun x => g (f x)) (nhdsWithin a A) (nhds c) := by
  have hA : ∀ᶠ x in nhdsWithin a A, x ∈ A :=
    (mem_inf_of_right (f := nhds a) (g := 𝓟 A) (s := A) (by
      simp))
  have hB : ∀ᶠ x in nhdsWithin a A, f x ∈ B := by
    refine hA.mono ?_
    intro x hx
    exact hf_map hx
  have hfB : Tendsto f (nhdsWithin a A) (𝓟 B) :=
    (tendsto_principal.2 hB)
  have hf' : Tendsto f (nhdsWithin a A) (nhdsWithin b B) :=
    (tendsto_inf.2 ⟨hf, hfB⟩)
  exact hg.comp hf'

/- tendsto_neg_quad_atTop_atBot. The quadratic polynomial `-x^2 + x` tends to `-∞` along
`Filter.atTop`. -/
#check (Real.tendsto_neg_sq_add_atTop_atBot :
    Tendsto (fun x : ℝ => -x ^ 2 + x) atTop atBot)

/- Example 3.5.9. For `h x = e ^ (-x^2 + x)`, we have `lim_{x → ∞} h x = 0`, using that
`-x^2 + x → -∞` and `e^y → 0` as `y → -∞`. -/
#check (Real.tendsto_exp_neg_sq_add_atTop :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 + x)) atTop (nhds 0))

end Section05
end Chap03
