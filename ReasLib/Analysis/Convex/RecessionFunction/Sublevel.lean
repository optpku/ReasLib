/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EReal
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.RecessionFunction.Directions
public import ReasLib.Analysis.Convex.RecessionFunction.Real
import ReasLib.Analysis.Convex.RayOrder
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.Sublevel
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Recession cones of sublevel sets

For a closed proper convex function, every nonempty real sublevel set
has the same recession directions. These are the directions of
nonpositive recession value, or equivalently the directions along
which the function is nonincreasing from every base point. The
lineality of these sublevel sets is the constancy space of the
recession profile. In finite dimension, one nonempty bounded sublevel
set implies boundedness of every real sublevel set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open Filter
open scoped Topology

namespace ERealFunction

/-- A recession direction of a Jensen-convex extended-real-valued function is a recession
direction of every real sublevel set. -/
theorem recessionConeEReal_subset_rayRecessionCone_sublevel
    {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal}
    (hfconv : IsConvex f) {α : ℝ} :
    recessionConeEReal f ⊆ Set.rayRecessionCone ℝ (realSublevelSet f α) := by
  intro y hy
  apply mem_recessionCone_of_add_mem (hfconv.convex_realSublevelSet α)
  intro x hx
  have hxdom : x ∈ effective_domain f := lt_of_le_of_lt hx (EReal.coe_lt_top α)
  exact (recessionConeEReal_step f hy hxdom).1.trans hx

/-- Every recession direction of a nonempty real sublevel set of a proper Jensen-convex lower
semicontinuous function is a recession direction of the function. -/
theorem rayRecessionCone_sublevel_subset_recessionConeEReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : IsConvex f)
    (hf_closed : LowerSemicontinuous f) {α : ℝ} (hne : (realSublevelSet f α).Nonempty) :
    Set.rayRecessionCone ℝ (realSublevelSet f α) ⊆ recessionConeEReal f := by
  intro y hy
  obtain ⟨x₀, hx₀⟩ := hne
  refine (mem_recessionConeEReal_iff f y).mpr fun x hx => EReal.sub_nonpos.mpr ?_
  let β := (f x).toReal
  have hβ : (β : EReal) = f x := EReal.coe_toReal (ne_of_lt hx) (hf.ne_bot x)
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let u (n : ℕ) : E := (1 - b n) • x + b n • (x₀ + ((n : ℝ) + 1) • y)
  let r (n : ℕ) : ℝ := (1 - b n) * β + b n * α
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The distant point on the sublevel ray contributes a unit translation in the limit.
  have hu_eq (n : ℕ) : u n = x + y + b n • (x₀ - x) := by
    have hb_mul : b n * ((n : ℝ) + 1) = 1 := by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      exact div_mul_cancel₀ 1 hn.ne'
    simp only [u, smul_add, smul_smul, hb_mul, one_smul, sub_smul, smul_sub]
    abel
  have hu : Tendsto u atTop (𝓝 (x + y)) := by
    simpa only [show u = fun n => x + y + b n • (x₀ - x) from funext hu_eq, zero_smul, add_zero]
      using (tendsto_const_nhds (x := x + y)).add (hb.smul_const (x₀ - x))
  have hr : Tendsto r atTop (𝓝 β) := by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hb).mul_const β).add (hb.mul_const α)
  -- The real comparison heights give epigraph points, and the limit stays in the epigraph.
  have hseq (n : ℕ) : (u n, r n) ∈ realEpigraph f := by
    have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hb₀ : 0 ≤ b n := div_nonneg zero_le_one (zero_le_one.trans hn)
    have hb₁ : b n ≤ 1 := (div_le_one (zero_lt_one.trans_le hn)).mpr hn
    have hz : f (x₀ + ((n : ℝ) + 1) • y) ≤ (α : EReal) :=
      Set.mem_rayRecessionCone_iff.mp hy hx₀ _ (zero_le_one.trans hn)
    have hweights := (isConvex_iff_two_weights f).mp hfconv
    have hj := hweights (x := x)
      (y := x₀ + ((n : ℝ) + 1) • y) (a := 1 - b n) (b := b n)
      (sub_nonneg.mpr hb₁) hb₀ (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.mpr hb₀)
    change f (u n) ≤ (r n : EReal)
    calc
      f (u n) ≤ ((1 - b n : ℝ) : EReal) * f x +
          (b n : EReal) * f (x₀ + ((n : ℝ) + 1) • y) := hj
      _ ≤ ((1 - b n : ℝ) : EReal) * f x + (b n : EReal) * (α : EReal) :=
        add_le_add le_rfl hmul
      _ = (r n : EReal) := by
        rw [← hβ]
        simp only [r, EReal.coe_add, EReal.coe_mul]
  have hlim := hf_closed.isClosed_real_epigraph.mem_of_tendsto
    (hu.prodMk_nhds hr) (Eventually.of_forall hseq)
  change f (x + y) ≤ (β : EReal) at hlim
  exact hβ ▸ hlim

/-- The recession directions of a nonempty real sublevel of a closed proper convex
coordinate function are exactly the recession directions of the function. -/
theorem mem_rayRecessionCone_realSublevelSet_iff {n : ℕ}
    (g : (Fin n → ℝ) → EReal) (hc : ClosedConvexFunction g)
    (hp : ProperConvexFunctionOn Set.univ g) {r : ℝ}
    (hne : (realSublevelSet g r).Nonempty) {y : Fin n → ℝ} :
    y ∈ Set.rayRecessionCone ℝ (realSublevelSet g r) ↔ y ∈ recessionConeEReal g := by
  have hproper : IsProperExtendedRealFunction g :=
    ⟨fun x => hp.2.2 x (Set.mem_univ x),
      effectiveDomain_univ_eq_effective_domain g ▸ properConvexFunctionOn_effectiveDomain_nonempty hp⟩
  have hepi : Convex ℝ (realEpigraph g) := by
    rw [← epigraph_univ_eq_realEpigraph]
    exact hc.convexFunctionOn_univ
  have hj : IsConvex g := by
    intro x z a ha ha'
    have hsub : (1 : EReal) - (a : EReal) = ((1 - a : ℝ) : EReal) := by
      simp only [EReal.coe_sub, EReal.coe_one]
    rw [hsub]
    rcases eq_or_lt_of_le ha with ha0 | ha
    · subst a
      simp
    rcases eq_or_lt_of_le ha' with ha1 | ha'
    · subst a
      simp
    by_cases hx : x ∈ effective_domain g
    · by_cases hz : z ∈ effective_domain g
      · exact (convex_epigraph_iff_jensen_on_dom g).mp hepi hx hz ha ha'
      · have hzTop : g z = ⊤ := top_unique (not_lt.mp hz)
        rw [hzTop, EReal.mul_top_of_pos (EReal.coe_pos.mpr (sub_pos.mpr ha')),
          EReal.add_top_of_ne_bot]
        · exact le_top
        · exact (EReal.mul_ne_bot _ _).2
            ⟨Or.inl (by simp), Or.inr (hproper.ne_bot x), Or.inl (by simp),
              Or.inl (EReal.coe_nonneg.mpr ha.le)⟩
    · have hxTop : g x = ⊤ := top_unique (not_lt.mp hx)
      rw [hxTop, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]
      have hne : ((1 - a : ℝ) : EReal) * g z ≠ ⊥ :=
        (EReal.mul_ne_bot ((1 - a : ℝ) : EReal) (g z)).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot z), Or.inl (EReal.coe_ne_top _),
            Or.inl (EReal.coe_nonneg.mpr (sub_nonneg.mpr ha'.le))⟩
      rw [EReal.top_add_of_ne_bot hne]
      exact le_top
  exact ⟨fun hy => rayRecessionCone_sublevel_subset_recessionConeEReal hproper hj hc.2 hne hy,
    fun hy => recessionConeEReal_subset_rayRecessionCone_sublevel hj hy⟩

/-- A proper convex function on `univ` has a nonempty real sublevel. -/
private theorem exists_nonempty_sublevel_of_proper_on_univ
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hfProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∃ α : ℝ, ({x : Fin n → ℝ | f x ≤ (α : EReal)} : Set (Fin n → ℝ)).Nonempty := by
  rcases hfProper.2.1 with ⟨p, hp⟩
  refine ⟨p.2, ⟨p.1, ?_⟩⟩
  simpa using hp.2

/-- For closed proper convex data, `recessionConeEReal` coincides
with the recession cone of some nonempty real sublevel set. -/
theorem exists_sublevel_eq_recessionConeEReal
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hfProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hfClosed : IsClosed {p : (Fin n → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    ∃ α : ℝ,
      ({x : Fin n → ℝ | f x ≤ (α : EReal)} : Set (Fin n → ℝ)).Nonempty ∧
        recessionConeEReal (F := (Fin n → ℝ)) f =
          Set.rayRecessionCone ℝ {x : Fin n → ℝ | f x ≤ (α : EReal)} := by
  obtain ⟨α, hα⟩ := exists_nonempty_sublevel_of_proper_on_univ f hfProper
  have hc : ClosedConvexFunction f :=
    ⟨hfProper.1, (lowerSemicontinuous_iff_isClosed_real_epigraph f).2 hfClosed⟩
  exact ⟨α, hα, Set.ext fun _ =>
    (mem_rayRecessionCone_realSublevelSet_iff f hc hfProper hα).symm⟩

/-- A recession direction of any nonempty real sublevel set of a closed proper convex
function makes every ray nonincreasing, at any real threshold. -/
theorem ray_le_of_mem_recessionCone_sublevel
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hfProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hfClosed : IsClosed {p : (Fin n → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (α : ℝ)
    (hsub_nonempty : ({x : Fin n → ℝ | f x ≤ (α : EReal)} : Set (Fin n → ℝ)).Nonempty)
    {d : Fin n → ℝ}
    (hd : d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f x ≤ (α : EReal)}) :
    ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x := by
  have hc : ClosedConvexFunction f :=
    ⟨hfProper.1, (lowerSemicontinuous_iff_isClosed_real_epigraph f).2 hfClosed⟩
  intro x t ht
  have htd : t • d ∈ Set.rayRecessionCone ℝ (realSublevelSet f α) :=
    Set.smul_mem_rayRecessionCone hd ht
  have hrec := (mem_rayRecessionCone_realSublevelSet_iff f hc hfProper hsub_nonempty).1 htd
  by_cases hx : x ∈ effective_domain f
  · exact (recessionConeEReal_step f hrec hx).1
  · have hxTop : f x = ⊤ := top_unique (not_lt.mp hx)
    rw [hxTop]
    exact le_top
/-- If the recession function vanishes in direction `y`, every nonnegative step along
`y` weakly decreases the closed proper convex objective from any effective-domain point. -/
theorem ray_le_of_recession_eq_zero {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {y : Fin n → ℝ} (hyZero : recessionFunctionEReal f y = 0) :
    ∀ lam : ℝ, 0 ≤ lam →
      ∀ x ∈ effective_domain f, f (x + lam • y) ≤ f x := by
  obtain ⟨α, hα⟩ := exists_nonempty_sublevel_of_proper_on_univ f hproper
  have hy : y ∈ recessionConeEReal f := show recessionFunctionEReal f y ≤ 0 from hyZero.le
  have hsub := (mem_rayRecessionCone_realSublevelSet_iff f hclosed hproper hα).2 hy
  intro lam hlam x _
  exact ray_le_of_mem_recessionCone_sublevel f hproper hclosed.2.isClosed_real_epigraph
    α hα hsub x lam hlam



end ERealFunction

open scoped Pointwise RealInnerProductSpace

/-- If all rays in direction `y` are antitone, then `y` is a recession direction of
every real sublevel set of `f`. -/
theorem Function.mem_rayRecessionCone_sublevel_of_antitone
    {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal} {r : ℝ} {y : E}
    (h : ∀ x : E, Antitone (fun t : ℝ => f (x + t • y))) :
    y ∈ Set.rayRecessionCone ℝ (realSublevelSet f r) := by
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t ht
  exact (Function.ray_antitone_iff_forward_le.mp h x t ht).trans hx

/-- If `x` is in a real sublevel set and `y` is a recession direction of that set,
the liminf along the ray from `x` in direction `y` at positive infinity is strictly below
`⊤`. -/
lemma liminf_lt_top_of_recessionCone_sublevel
    {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {r : ℝ} {x y : E}
    (hx : (f x : EReal) ≤ (r : EReal))
    (hy : y ∈ Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r)) :
    Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop < (⊤ : EReal) := by
  have hE : ∀ᶠ t : ℝ in Filter.atTop, (f (x + t • y) : EReal) ≤ (r : EReal) :=
    Filter.eventually_atTop.2 ⟨0, fun t ht => Set.mem_rayRecessionCone_iff.mp hy hx t ht⟩
  exact (Filter.liminf_le_of_frequently_le' hE.frequently).trans_lt (EReal.coe_lt_top r)

/-- For a closed proper convex function with the specified recession increment supremum,
a recession direction of one nonempty real sublevel gives antitone rays at every base point. -/
lemma antitone_all_of_mem_recessionCone_sublevel {n : Nat}
    {f : EuclideanSpace Real (Fin n) → Real} {f0_plus : EuclideanSpace Real (Fin n) → EReal}
    (hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hfproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y) =
          recessionIncrementSupOn Set.univ
            (fun x => f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x)) y)
    {r : Real}
    (hnonempty :
      (realSublevelSet (fun x => (f x : EReal)) r : Set _).Nonempty)
    {y : EuclideanSpace Real (Fin n)}
    (hy :
      y ∈ Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r)) :
    ∀ x : EuclideanSpace Real (Fin n), Antitone (fun t : ℝ => f (x + t • y)) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let g : (Fin n → Real) → Real := fun x => f (e.symm x)
  let g0_plus : (Fin n → Real) → EReal := fun y => f0_plus (e.symm y)
  have htheorem :=
    recessionFunction_ray_antitone_iff (f := g) (f0_plus := g0_plus) (hf := hfproper)
      (hf0_plus := hf0_plus) (y := e y)
  rcases hnonempty with ⟨x0, hx0⟩
  have hlim_lt' :
      Filter.liminf (fun t : ℝ => (f (x0 + t • y) : EReal)) Filter.atTop < (⊤ : EReal) :=
    liminf_lt_top_of_recessionCone_sublevel (f := f) (r := r) (x := x0) (y := y) hx0 hy
  have hfun :
      (fun t : ℝ => (g (e x0 + t • e y) : EReal)) =
        fun t : ℝ => (f (x0 + t • y) : EReal) := by
    funext t
    simp [g]
  have hlim_lt :
      Filter.liminf (fun t : ℝ => (g (e x0 + t • e y) : EReal)) Filter.atTop < (⊤ : EReal) := by
    simpa [hfun] using hlim_lt'
  have hanti0 : Antitone (fun t : ℝ => g (e x0 + t • e y)) :=
    (htheorem.1) (e x0) hlim_lt
  have hx0_dom :
      e x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (g x : EReal)) := by
    rw [effectiveDomain_eq]
    exact ⟨Set.mem_univ _, EReal.coe_lt_top _⟩
  have hclosed' : ERealFunction.ClosedConvexFunction (fun x => (g x : EReal)) := by
    simpa [g] using! hfclosed
  have hanti_all' :
      ∀ x : Fin n → Real, Antitone (fun t : ℝ => g (x + t • e y)) :=
    (htheorem.2.2) hclosed' ⟨e x0, hx0_dom, hanti0⟩
  intro x
  have hanti' := hanti_all' (e x)
  simpa [g] using hanti'

/-- The recession cone of any nonempty real sublevel of a closed proper convex function
consists of the directions with nonpositive recession increment supremum. -/
lemma rayRecessionCone_sublevel_eq_recession_nonpos {n : Nat}
    {f : EuclideanSpace Real (Fin n) → Real} {f0_plus : EuclideanSpace Real (Fin n) → EReal}
    (hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hfproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y) =
          recessionIncrementSupOn Set.univ
            (fun x => f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x)) y)
    {r : Real}
    (hnonempty :
      (realSublevelSet (fun x => (f x : EReal)) r : Set _).Nonempty) :
    Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r) =
      {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let g : (Fin n → Real) → Real := fun x => f (e.symm x)
  let g0_plus : (Fin n → Real) → EReal := fun y => f0_plus (e.symm y)
  ext y
  constructor
  · intro hy
    have hanti :
        ∀ x : EuclideanSpace Real (Fin n), Antitone (fun t : ℝ => f (x + t • y)) :=
      antitone_all_of_mem_recessionCone_sublevel (f := f) (f0_plus := f0_plus) hfclosed
        hfproper hf0_plus hnonempty hy
    have htheorem :=
      recessionFunction_ray_antitone_iff (f := g) (f0_plus := g0_plus) (hf := hfproper)
        (hf0_plus := hf0_plus) (y := e y)
    have hanti' : ∀ x : Fin n → Real, Antitone (fun t : ℝ => g (x + t • e y)) := by
      intro x
      have hanti_x := hanti (e.symm x)
      simpa [g, e, map_add, map_smul] using! hanti_x
    have hle : g0_plus (e y) ≤ 0 := (htheorem.2.1).1 hanti'
    simpa [g0_plus, e] using! hle
  · intro hy
    have htheorem :=
      recessionFunction_ray_antitone_iff (f := g) (f0_plus := g0_plus) (hf := hfproper)
        (hf0_plus := hf0_plus) (y := e y)
    have hle : g0_plus (e y) ≤ 0 := by
      simpa [g0_plus, e] using! hy
    have hanti' : ∀ x : Fin n → Real, Antitone (fun t : ℝ => g (x + t • e y)) :=
      (htheorem.2.1).2 hle
    have hanti :
        ∀ x : EuclideanSpace Real (Fin n), Antitone (fun t : ℝ => f (x + t • y)) := by
      intro x
      have hanti_x := hanti' (e x)
      simpa [g, e, map_add, map_smul] using! hanti_x
    have hantiE :
        ∀ x : EuclideanSpace Real (Fin n),
          Antitone (fun t : ℝ => (f (x + t • y) : EReal)) := by
      intro x s t hst
      exact (EReal.coe_le_coe_iff).2 (hanti x hst)
    exact
      Function.mem_rayRecessionCone_sublevel_of_antitone (f := fun x => (f x : EReal)) (r := r) (y := y)
        hantiE

/-- All nonempty real sublevels of a closed proper convex function have the same recession
cone and lineality space: the nonpositive directions and the constancy space of its
recession increment supremum, respectively. -/
theorem sublevel_recessionCone_and_lineality {n : Nat}
    {f : EuclideanSpace Real (Fin n) → Real}
    {f0_plus : EuclideanSpace Real (Fin n) → EReal}
    (hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hfproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y) =
          recessionIncrementSupOn Set.univ
            (fun x => f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x)) y) :
    ∀ {r : Real},
      (realSublevelSet (fun x => (f x : EReal)) r : Set _).Nonempty →
        Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r) =
          {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} ∧
        (-Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r)) ∩
            Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r) =
          Function.constancySpace f0_plus := by
  intro r hnonempty
  have hrc :
      Set.rayRecessionCone ℝ (realSublevelSet (fun x => (f x : EReal)) r) =
        {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} :=
    rayRecessionCone_sublevel_eq_recession_nonpos (f := f) (f0_plus := f0_plus) hfclosed hfproper
      hf0_plus hnonempty
  refine ⟨hrc, ?_⟩
  exact
    Function.neg_rayRecessionCone_inter_eq_constancySpace (S := realSublevelSet (fun x => (f x : EReal)) r) (f0_plus := f0_plus) hrc

/-- If a real-valued function is closed and convex in coordinates, its real sublevel
sets in Euclidean space are closed and convex. -/
lemma sublevel_isClosed_convex_of_closedConvex {n : Nat}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (r : Real) :
    IsClosed (realSublevelSet (fun x => (f x : EReal)) r) ∧
      Convex Real (realSublevelSet (fun x => (f x : EReal)) r) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let g : (Fin n → Real) → EReal := fun x => (f (e.symm x) : EReal)
  have hclosed_sub : IsClosed {x : Fin n → Real | g x ≤ (r : EReal)} :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets g).1 hfclosed.2 r
  have hconv_sub : Convex Real {x : Fin n → Real | g x ≤ (r : EReal)} :=
    (convexFunction_level_sets_convex (f := g) hfclosed.1 (α := (r : EReal))).2
  let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) := e.toLinearMap
  have hclosed_pre :
      IsClosed (e ⁻¹' {x : Fin n → Real | g x ≤ (r : EReal)}) :=
    hclosed_sub.preimage e.continuous
  have hconv_pre :
      Convex Real (A ⁻¹' {x : Fin n → Real | g x ≤ (r : EReal)}) :=
    hconv_sub.linear_preimage A
  refine ⟨?_, ?_⟩
  · have hclosed_pre' :
        IsClosed {x : EuclideanSpace Real (Fin n) | g (e x) ≤ (r : EReal)} := by
      simpa using hclosed_pre
    change IsClosed {x : EuclideanSpace Real (Fin n) | (f x : EReal) ≤ (r : EReal)}
    simpa [g] using hclosed_pre'
  · have hconv_pre' :
        Convex Real {x : EuclideanSpace Real (Fin n) | g (A x) ≤ (r : EReal)} := by
      simpa using hconv_pre
    change Convex ℝ {x : EuclideanSpace Real (Fin n) | (f x : EReal) ≤ (r : EReal)}
    simpa [A, g] using hconv_pre'

/-- Every real sublevel of a closed proper convex function is bounded if one real
sublevel is nonempty and bounded. -/
theorem sublevel_bounded_of_nonempty_bounded_sublevel {n : Nat}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    (hfproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => (f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) : EReal)))
    {r0 : Real}
    (hlevel :
      (realSublevelSet (fun x => (f x : EReal)) r0 : Set _).Nonempty)
    (hbounded :
      Bornology.IsBounded
        (realSublevelSet (fun x => (f x : EReal)) r0 : Set _)) :
    ∀ r : Real,
      Bornology.IsBounded (realSublevelSet (fun x => (f x : EReal)) r : Set _) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let g : (Fin n → ℝ) → ℝ := fun x => f (e.symm x)
  let f0_plus : EuclideanSpace ℝ (Fin n) → EReal := fun y =>
    recessionIncrementSupOn Set.univ g (e y)
  have hf0_plus : ∀ y : Fin n → ℝ,
      f0_plus (e.symm y) = recessionIncrementSupOn Set.univ g y := by
    intro y
    rw [show f0_plus (e.symm y) = recessionIncrementSupOn Set.univ g (e (e.symm y)) from rfl,
      e.apply_symm_apply]
  intro r
  by_cases hS :
      (realSublevelSet (fun x => (f x : EReal)) r : Set _) = ∅
  · rw [hS]
    exact Bornology.isBounded_empty
  · have hnonempty :
        (realSublevelSet (fun x => (f x : EReal)) r : Set _).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hS
    have hclosed_convex_r0 :
        IsClosed (realSublevelSet (fun x => (f x : EReal)) r0) ∧
          Convex Real (realSublevelSet (fun x => (f x : EReal)) r0) :=
      sublevel_isClosed_convex_of_closedConvex (f := f) hfclosed r0
    have hrec0 :
        Set.rayRecessionCone ℝ
            (realSublevelSet (fun x => (f x : EReal)) r0) =
          {0} := by
      exact
        (bounded_iff_recessionCone_eq_singleton_zero
          (C := realSublevelSet (fun x => (f x : EReal)) r0) hlevel
          hclosed_convex_r0.1 hclosed_convex_r0.2).1 hbounded
    have hrc0 :
        Set.rayRecessionCone ℝ
            (realSublevelSet (fun x => (f x : EReal)) r0) =
          {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} :=
      rayRecessionCone_sublevel_eq_recession_nonpos (f := f) (f0_plus := f0_plus) hfclosed hfproper
        hf0_plus hlevel
    have hcone_eq : {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} = {0} := by
      exact hrc0.symm.trans hrec0
    have hrc :
        Set.rayRecessionCone ℝ
            (realSublevelSet (fun x => (f x : EReal)) r) =
          {y : EuclideanSpace Real (Fin n) | f0_plus y ≤ 0} :=
      rayRecessionCone_sublevel_eq_recession_nonpos (f := f) (f0_plus := f0_plus) hfclosed hfproper
        hf0_plus hnonempty
    have hrec :
        Set.rayRecessionCone ℝ
            (realSublevelSet (fun x => (f x : EReal)) r) =
          {0} := by
      simpa [hcone_eq] using hrc
    have hclosed_convex_r :
        IsClosed (realSublevelSet (fun x => (f x : EReal)) r) ∧
          Convex Real (realSublevelSet (fun x => (f x : EReal)) r) :=
      sublevel_isClosed_convex_of_closedConvex (f := f) hfclosed r
    exact
      (bounded_iff_recessionCone_eq_singleton_zero
        (C := realSublevelSet (fun x => (f x : EReal)) r) hnonempty
        hclosed_convex_r.1 hclosed_convex_r.2).2 hrec
