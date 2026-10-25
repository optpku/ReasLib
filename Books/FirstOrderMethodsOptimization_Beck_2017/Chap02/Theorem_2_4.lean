import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import ReasLib.Topology.Semicontinuity.EReal

-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [TopologicalSpace E]

-- Proof sketch: apply `LowerSemicontinuousOn.exists_isMinOn` on the compact set `C`; then compare
-- the minimizer with a point of `C ∩ effective_domain f` to show
-- that the minimizing point also lies in `effective_domain f`.
/- Theorem 2.4 (2): if `f` is lower semicontinuous on a compact set `C` and `C` meets the
effective domain of `f`, then `f` attains its minimum on `C`, and the minimizer can be chosen in
the effective domain. -/
#check (_root_.exists_isMinOn_on_compact :
    ∀ (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (hC : IsCompact C)
    (hCdom : (C ∩ effective_domain f).Nonempty),
    ∃ x ∈ C ∩ effective_domain f, IsMinOn f C x)

-- Proof sketch: if `C` is empty, any real number is a lower bound. Otherwise choose a minimizer
-- `x⋆` from the owner theorem `LowerSemicontinuousOn.exists_isMinOn`. If `f x⋆ = ⊤`, then
-- minimality forces `f = ⊤` on `C`, so again any real number is a lower bound. If `f x⋆ ≠ ⊤`,
-- the local non-`⊥` hypothesis on `C` makes `(f x⋆).toReal` a genuine real number whose coercion
-- back to `EReal` equals `f x⋆`, and minimality gives the desired lower bound.
/- Theorem 2.4 (1): if `f` is lower semicontinuous on a compact set `C`, never takes the value
`-∞` on `C`, then `f` admits a real lower bound on `C`. -/
#check (_root_.exists_real_lower_bound_on_compact :
    ∀ (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (h_ne_bot : ∀ x ∈ C, f x ≠ ⊥)
    (hC : IsCompact C),
    ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x)

section

variable {E : Type u} [PseudoMetricSpace E] [ProperSpace E]

-- Proof sketch: choose `x₀ ∈ effective_domain f` from properness and minimize `f` on the closed
-- bounded real sublevel set `{x | f x ≤ (f x₀).toReal}`. Properness makes that sublevel set
-- compact, and points outside it have strictly larger objective value, so the same minimizer is
-- global.
/- A proper lower-semicontinuous extended-real-valued function on a proper pseudometric space,
whose real sublevel sets are all bounded, attains its minimum on `univ`. The minimizer can be
chosen in the effective domain. -/
#check (_root_.exists_isMinOn_univ_of_bounded_real_sublevelSets :
    ∀ (f : E → EReal)
    (hproper : IsProperExtendedRealFunction f) (h_lsc : LowerSemicontinuous f)
    (hlevel : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)}),
    ∃ x ∈ effective_domain f, IsMinOn f Set.univ x)

end
