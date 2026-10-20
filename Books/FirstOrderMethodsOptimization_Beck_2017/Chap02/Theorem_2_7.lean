module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import ReasLib.Analysis.Convex.PartialInfimum
import Mathlib.Tactic.Ring

@[expose] public section

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommMonoid V] [Module ℝ V]

/-- Helper for Theorem 2.7: a strict upper bound on the fiber infimum gives a fiber point below
that bound. -/
lemma exists_fiber_lt_of_sInf_range_lt [Nonempty V]
    {f : E × V → EReal} {x : E} {a : EReal}
    (h : sInf (Set.range (fun y : V ↦ f (x, y))) < a) :
    ∃ y : V, f (x, y) < a := by
  -- Convert the strict `sInf` bound into an actual fiber witness using the standard `csInf` API.
  obtain ⟨z, hzmem, hza⟩ := exists_lt_of_csInf_lt
    (s := Set.range (fun y : V ↦ f (x, y)))
    (Set.range_nonempty _)
    h
  rcases hzmem with ⟨y, rfl⟩
  exact ⟨y, hza⟩

/-- Helper for Theorem 2.7: bounds by `r + ε` for every positive `ε` imply a bound by `r`. -/
lemma ereal_le_coe_of_forall_pos_add {z : EReal} {r : ℝ}
    (h : ∀ ε > 0, z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  -- Separate `z` from `r` by a real number and use the hypothesis with that positive gap.
  by_contra hzr
  have hrz : (r : EReal) < z := lt_of_not_ge hzr
  obtain ⟨s, hrs, hsz⟩ := EReal.exists_between_coe_real hrz
  have hrs' : r < s := EReal.coe_lt_coe_iff.mp hrs
  have hsEq : r + (s - r) = s := by ring
  have hzle : z ≤ (s : EReal) := by
    simpa [hsEq] using h (s - r) (sub_pos.mpr hrs')
  exact (not_le.mpr hsz) hzle

/- Helper for Theorem 2.7: an `ε`-approximate pair of fiber minimizers yields an
`ε`-approximate convexity bound for the partial infimum. -/
#check (_root_.partialInf_combo_le_addEps_of_epigraph :
  ∀ [Nonempty V] {f : E × V → EReal}, is_convex_function f →
    ∀ {x₁ x₂ : E} {r₁ r₂ a b ε : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → 0 < ε →
      sInf (Set.range (fun y : V ↦ f (x₁, y))) ≤ (r₁ : EReal) →
      sInf (Set.range (fun y : V ↦ f (x₂, y))) ≤ (r₂ : EReal) →
      sInf (Set.range (fun y : V ↦ f (a • x₁ + b • x₂, y)))
        ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal))

/- Theorem 2.7: convexity is preserved under partial minimization. In Lean, the source value
function `x ↦ inf_y f (x, y)` is realized as
`x ↦ sInf (Set.range (fun y : V ↦ f (x, y)))`. -/
#check (_root_.partial_infimum_is_convex_function :
  ∀ {f : E × V → EReal}, is_convex_function f →
    is_convex_function (fun x ↦ sInf (Set.range (fun y : V ↦ f (x, y)))))

/- Companion rewriting of `partial_infimum_is_convex_function` in `iInf` notation. -/
#check (_root_.partial_iInf_is_convex_function :
  ∀ {f : E × V → EReal}, is_convex_function f →
    is_convex_function (fun x ↦ ⨅ y : V, f (x, y)))

end
