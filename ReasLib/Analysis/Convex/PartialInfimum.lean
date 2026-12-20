/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import ReasLib.Analysis.Convex.FiberInfimum
public import ReasLib.Analysis.Convex.FiniteEpigraph
public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Partial infima and convexity

Taking the infimum over one coordinate of a jointly convex extended-real
function preserves convexity under the stated hypotheses. The constrained
construction `partialInfProjection` takes the infimum over fibers of a
feasible set. For the unconstrained construction, sublevel membership is
characterized by the existence of a slice value within every positive
tolerance of the level.

The module also treats real-valued infima of vertical sections, positive
homogeneity for conic sets, and convexity of infima over translates of a
fixed convex set. The latter construction yields a continuous function in
finite dimensions when the objective is convex everywhere and the
translate-wise infima are finite.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 5 and 10.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 3 and 5.
-/

@[expose] public section

universe u v w

section

variable {E : Type u} {V : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommMonoid V] [Module ℝ V]

omit [AddCommMonoid E] [Module ℝ E] [AddCommMonoid V] [Module ℝ V] in
/-- A strict upper bound on a fiber infimum yields a fiber point below that bound. -/
lemma exists_fiber_lt_of_sInf_range_lt [Nonempty V]
    {f : E × V → EReal} {x : E} {a : EReal}
    (h : sInf (Set.range (fun y : V ↦ f (x, y))) < a) :
    ∃ y : V, f (x, y) < a := by
  obtain ⟨z, hzmem, hza⟩ := exists_lt_of_csInf_lt
    (s := Set.range (fun y : V ↦ f (x, y)))
    (Set.range_nonempty _)
    h
  rcases hzmem with ⟨y, rfl⟩
  exact ⟨y, hza⟩

omit [AddCommMonoid E] [Module ℝ E] [AddCommMonoid V] [Module ℝ V] in
/-- Bounds by `r + ε` for every positive `ε` imply an EReal bound by `r`. -/
lemma ereal_le_coe_of_forall_pos_add {z : EReal} {r : ℝ}
    (h : ∀ ε > 0, z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  by_contra hzr
  have hrz : (r : EReal) < z := lt_of_not_ge hzr
  obtain ⟨s, hrs, hsz⟩ := EReal.exists_between_coe_real hrz
  have hrs' : r < s := EReal.coe_lt_coe_iff.mp hrs
  have hsEq : r + (s - r) = s := by ring
  have hzle : z ≤ (s : EReal) := by
    simpa [hsEq] using h (s - r) (sub_pos.mpr hrs')
  exact (not_le.mpr hsz) hzle

/-- For a function with convex real epigraph, real bounds on two fiber infima give
an arbitrarily accurate convex-combination bound on the intermediate fiber infimum. -/
lemma partialInf_combo_le_addEps_of_epigraph [Nonempty V]
    {f : E × V → EReal} (hf : is_convex_function f)
    {x₁ x₂ : E} {r₁ r₂ a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε)
    (hx₁ : sInf (Set.range (fun y : V ↦ f (x₁, y))) ≤ (r₁ : EReal))
    (hx₂ : sInf (Set.range (fun y : V ↦ f (x₂, y))) ≤ (r₂ : EReal)) :
    sInf (Set.range (fun y : V ↦ f (a • x₁ + b • x₂, y)))
      ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
  -- Upgrade the endpoint epigraph bounds to strict `rᵢ + ε` bounds so that `csInf` gives witnesses.
  have hx₁lt : sInf (Set.range (fun y : V ↦ f (x₁, y))) < ((r₁ + ε : ℝ) : EReal) := by
    exact lt_of_le_of_lt hx₁ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε))
  have hx₂lt : sInf (Set.range (fun y : V ↦ f (x₂, y))) < ((r₂ + ε : ℝ) : EReal) := by
    exact lt_of_le_of_lt hx₂ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₂ hε))
  obtain ⟨z₁, ⟨y₁, rfl⟩, hy₁⟩ := exists_lt_of_csInf_lt
    (s := Set.range (fun y : V ↦ f (x₁, y))) (Set.range_nonempty _) hx₁lt
  obtain ⟨z₂, ⟨y₂, rfl⟩, hy₂⟩ := exists_lt_of_csInf_lt
    (s := Set.range (fun y : V ↦ f (x₂, y))) (Set.range_nonempty _) hx₂lt
  have hfepi : Convex ℝ {p : (E × V) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    (is_convex_function_iff_convex_real_epigraph f).mp hf
  have hmem₁ :
      ((((x₁, y₁) : E × V), r₁ + ε) : (E × V) × ℝ) ∈ {p : (E × V) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    exact le_of_lt hy₁
  have hmem₂ :
      ((((x₂, y₂) : E × V), r₂ + ε) : (E × V) × ℝ) ∈ {p : (E × V) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    exact le_of_lt hy₂
  -- Convexity of the epigraph of `f` controls the convex combination of the approximate minimizers.
  have hvalue :
      f (a • x₁ + b • x₂, a • y₁ + b • y₂)
        ≤ ((a * (r₁ + ε) + b * (r₂ + ε) : ℝ) : EReal) := by
    simpa using (convex_iff_add_mem.mp hfepi) hmem₁ hmem₂ ha hb hab
  have hsInf :
      sInf (Set.range (fun y : V ↦ f (a • x₁ + b • x₂, y)))
        ≤ f (a • x₁ + b • x₂, a • y₁ + b • y₂) := by
    exact sInf_le (Set.mem_range_self (a • y₁ + b • y₂))
  have hring : a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + ε := by
    nlinarith [hab]
  have hvalue' :
      f (a • x₁ + b • x₂, a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    rwa [hring] at hvalue
  exact hsInf.trans hvalue'

/-- The fiber infimum of an extended-real-valued function with convex real epigraph
has a convex real epigraph. -/
theorem partial_infimum_is_convex_function
    {f : E × V → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ sInf (Set.range (fun y : V ↦ f (x, y)))) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  by_cases hV : Nonempty V
  · rw [convex_iff_add_mem]
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases p₁ with ⟨x₁, r₁⟩
    rcases p₂ with ⟨x₂, r₂⟩
    -- The partial infimum need not be attained, so use approximate fiber minimizers.
    have happrox : ∀ ε > 0,
        sInf (Set.range (fun y : V ↦ f (a • x₁ + b • x₂, y)))
          ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
      intro ε hε
      exact partialInf_combo_le_addEps_of_epigraph hf ha hb hab hε hp₁ hp₂
    apply EReal.le_of_forall_lt_iff_le.mp
    intro s hs
    have hgap : 0 < s - (a * r₁ + b * r₂) :=
      sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs)
    have hsEq : a * r₁ + b * r₂ + (s - (a * r₁ + b * r₂)) = s := by ring
    simpa [hsEq] using happrox (s - (a * r₁ + b * r₂)) hgap
  · have hIsEmpty : IsEmpty V := not_nonempty_iff.mp hV
    rw [convex_iff_add_mem]
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases p₁ with ⟨x₁, r₁⟩
    have hp₁' : sInf (Set.range (fun y : V ↦ f (x₁, y))) ≤ (r₁ : EReal) := hp₁
    -- If the fiber is empty, the partial infimum is `⊤`, so no real epigraph point can exist.
    have hsInfTop : sInf (Set.range (fun y : V ↦ f (x₁, y))) = (⊤ : EReal) := by
      rw [Set.range_eq_empty_iff.2 hIsEmpty, sInf_empty]
    have htop : (⊤ : EReal) ≤ (r₁ : EReal) := by
      simp [hsInfTop] at hp₁'
    exact (not_lt_of_ge htop (EReal.coe_lt_top r₁)).elim

/-- Taking the indexed infimum over one variable preserves convexity of the real epigraph. -/
theorem partial_iInf_is_convex_function
    {f : E × V → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ ⨅ y : V, f (x, y)) := by
  simpa using! partial_infimum_is_convex_function hf

end

namespace ERealFunction

variable {H : Type u} {K : Type v}

/-- The marginal function of a `]-∞,+∞]`-valued function on a product takes the infimum over
the second variable. -/
noncomputable def marginalFunction (F : H × K → Set.Ioi (⊥ : EReal)) : H → EReal :=
  fun x ↦ sInf (Set.range fun y : K ↦ (F (x, y) : EReal))

/-- The marginal at a point is bounded above by each value on the corresponding fiber. -/
theorem marginalFunction_le (F : H × K → Set.Ioi (⊥ : EReal)) (x : H) (y : K) :
    marginalFunction F x ≤ (F (x, y) : EReal) := by
  rw [marginalFunction]
  exact sInf_le (Set.mem_range_self y)

/-- A strict upper bound on the marginal admits a fiber value strictly below that bound. -/
lemma exists_lt_fiber_of_marginalFunction_lt
    (F : H × K → Set.Ioi (⊥ : EReal)) {x : H} {ξ : EReal}
    (hξ : marginalFunction F x < ξ) :
    ∃ y : K, (F (x, y) : EReal) < ξ := by
  rw [marginalFunction] at hξ
  obtain ⟨z, hzmem, hzlt⟩ := sInf_lt_iff.mp hξ
  rw [Set.mem_range] at hzmem
  obtain ⟨y, rfl⟩ := hzmem
  exact ⟨y, hzlt⟩

variable [AddCommGroup H] [Module ℝ H]
variable [AddCommGroup K] [Module ℝ K]

/-- If the input is Jensen convex on the whole product, every marginal value is strictly
below `⊤`. -/
lemma marginalFunction_lt_top
    (F : H × K → Set.Ioi (⊥ : EReal)) (hF : IsConvexOn F Set.univ) (x : H) :
    marginalFunction F x < ⊤ := by
  obtain ⟨⟨_, y₀⟩, -⟩ := hF.nonempty
  exact (marginalFunction_le F x y₀).trans_lt
    (mem_effective_domain.mp (hF.subset_effective_domain (Set.mem_univ (x, y₀))))

/-- Jensen's inequality on the whole product, with the convex combination written
in coordinates. -/
private lemma convex_pair_value_le
    (F : H × K → Set.Ioi (⊥ : EReal)) (hF : IsConvexOn F Set.univ)
    {x₁ x₂ : H} {y₁ y₂ : K} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (F (α • x₁ + (1 - α) • x₂, α • y₁ + (1 - α) • y₂) : EReal) ≤
      (α : EReal) * (F (x₁, y₁) : EReal) +
        ((1 - α : ℝ) : EReal) * (F (x₂, y₂) : EReal) := by
  have hcoef : (1 - (α : EReal)) = ((1 - α : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    norm_num
  simpa only [Prod.smul_mk, Prod.mk_add_mk, hcoef] using
    hF.ineq (Set.mem_univ (x₁, y₁)) (Set.mem_univ (x₂, y₂)) hα0 hα1

/-- Infimizing a Jensen-convex `]-∞,+∞]`-valued function on a product over the second variable
gives a marginal that satisfies Jensen's inequality for all weights in `[0, 1]`. -/
theorem marginalFunction_convex
    (F : H × K → Set.Ioi (⊥ : EReal)) (hF : IsConvexOn F Set.univ)
    {x₁ x₂ : H} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    marginalFunction F (α • x₁ + (1 - α) • x₂) ≤
      (α : EReal) * marginalFunction F x₁ +
        ((1 - α : ℝ) : EReal) * marginalFunction F x₂ := by
  have hinput : is_convex_function (fun p : H × K ↦ (F p : EReal)) := by
    refine (convex_epigraph_iff_jensen_on_dom (fun p : H × K ↦ (F p : EReal))).2 ?_
    rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ _ _ β hβ0 hβ1
    exact convex_pair_value_le F hF (x₁ := z₁) (x₂ := z₂) (y₁ := y₁) (y₂ := y₂) hβ0 hβ1
  -- The epigraph proof uses approximate fiber minimizers, so the infimum need not be attained.
  have hmarginal : is_convex_function (marginalFunction F) :=
    partial_infimum_is_convex_function hinput
  exact (convex_epigraph_iff_closedSegment_jensen (marginalFunction F)).mp hmarginal
    x₁ x₂ α ⟨hα0, hα1⟩ (mem_effective_domain.mpr (marginalFunction_lt_top F hF x₁))
    (mem_effective_domain.mpr (marginalFunction_lt_top F hF x₂))

end ERealFunction

noncomputable section

variable {X : Type u} {Y : Type v}

/-- The constrained partial infimum of `φ` over the fiber of `Q` above `x`, recorded in `EReal`
so that unbounded-below fibers are represented faithfully by `⊥`. -/
def partialInfProjection (Q : Set (X × Y)) (φ : X × Y → EReal) : X → EReal :=
  fun x ↦ sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x})

/-- Evaluating the constrained partial infimum gives the infimum of the `φ`-values attained on
the feasible fiber above `x`. -/
@[simp] theorem partialInfProjection_eq_sInf
    {Q : Set (X × Y)} {φ : X × Y → EReal} {x : X} :
    partialInfProjection Q φ x =
      sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) :=
  rfl

/-- The constrained partial infimum is the infimum on the fiber of the first-coordinate
map from the feasible subtype. -/
theorem partialInfProjection_eq_fiberInfimum
    (Q : Set (X × Y)) (φ : X × Y → EReal) (x : X) :
    partialInfProjection Q φ x =
      fiberInfimum (fun z : Q ↦ z.val.1) (fun z : Q ↦ φ z.val) x := by
  rw [partialInfProjection_eq_sInf, fiberInfimum_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨z, ⟨hzQ, hzx⟩, rfl⟩
    exact ⟨⟨z, hzQ⟩, hzx, rfl⟩
  · rintro ⟨⟨z, hzQ⟩, hzx, rfl⟩
    exact ⟨z, ⟨hzQ, hzx⟩, rfl⟩

/-- The unconstrained partial infimum of `F` at `x` is bounded above by every slice value
`F (x, y)`. -/
lemma partialInfProjection_univ_le_apply
    (F : X × Y → EReal) (x : X) (y : Y) :
    partialInfProjection Set.univ F x ≤ F (x, y) := by
  rw [partialInfProjection_eq_sInf]
  exact sInf_le (Set.mem_image_of_mem F ⟨Set.mem_univ _, rfl⟩)

/-- If the unconstrained partial infimum at `x` is finite, any slice value `F (x, y)`
bounded above by a real number is finite. -/
lemma mem_finite_slice_of_partialInfProjection_le
    {F : X × Y → EReal} {x : X} {y : Y} {r : ℝ}
    (hx : x ∈ {z | partialInfProjection Set.univ F z ≠ ⊤ ∧
      partialInfProjection Set.univ F z ≠ ⊥})
    (hxy : F (x, y) ≤ (r : EReal)) :
    x ∈ {z | F (z, y) ≠ ⊤ ∧ F (z, y) ≠ ⊥} := by
  refine ⟨ne_of_lt (hxy.trans_lt (EReal.coe_lt_top r)), ?_⟩
  intro hbot
  have hproj_le_bot : partialInfProjection Set.univ F x ≤ (⊥ : EReal) := by
    simpa only [hbot] using partialInfProjection_univ_le_apply F x y
  exact hx.2 (le_antisymm hproj_le_bot bot_le)

/-- The sublevel set of an unconstrained partial infimum at a real level is the intersection,
over positive extended-real tolerances, of the unions of the corresponding relaxed slice
sublevel sets. This includes fibers whose infimum is `⊥`. -/
theorem partialInfProjection_univ_sublevel_eq
    (F : X × Y → EReal) (level : ℝ) :
    {x | partialInfProjection Set.univ F x ≤ (level : EReal)} =
      ⋂ (ε : EReal) (_ : 0 < ε), ⋃ y : Y, {x | F (x, y) ≤ (level : EReal) + ε} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro hx ε hε
    have hlt : partialInfProjection Set.univ F x < (level : EReal) + ε := by
      apply lt_of_le_of_lt hx
      by_cases hε_top : ε = ⊤
      · rw [hε_top, EReal.coe_add_top]
        exact EReal.coe_lt_top level
      · have hε_bot : ε ≠ ⊥ := ne_of_gt (bot_le.trans_lt hε)
        lift ε to ℝ using ⟨hε_top, hε_bot⟩
        change ((0 : ℝ) : EReal) < (ε : EReal) at hε
        rw [← EReal.coe_add]
        exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right level (EReal.coe_lt_coe_iff.mp hε))
    rw [partialInfProjection_eq_sInf] at hlt
    obtain ⟨_, ⟨⟨x', y⟩, ⟨_, hx'⟩, rfl⟩, hy⟩ := sInf_lt_iff.mp hlt
    cases hx'
    exact ⟨y, hy.le⟩
  · intro happrox
    apply ereal_le_coe_of_forall_pos_add
    intro ε hε
    have hε' : (0 : EReal) < (ε : EReal) := EReal.coe_lt_coe_iff.mpr hε
    obtain ⟨y, hy⟩ := happrox (ε : EReal) hε'
    rw [EReal.coe_add]
    exact (partialInfProjection_univ_le_apply F x y).trans hy

/-- An unconstrained partial infimum at `x` is at most a real level if and only if each
positive extended-real tolerance admits a slice value at most that level plus the tolerance. -/
theorem partialInfProjection_univ_le_iff
    (F : X × Y → EReal) (x : X) (level : ℝ) :
    partialInfProjection Set.univ F x ≤ (level : EReal) ↔
      ∀ ε : EReal, 0 < ε → ∃ y : Y, F (x, y) ≤ (level : EReal) + ε := by
  simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion] using
    iff_of_eq (congrArg (fun s : Set X ↦ x ∈ s) (partialInfProjection_univ_sublevel_eq F level))

/-- On the finite-value domain of the unconstrained partial infimum, membership in a real
sublevel set is equivalent to having a finite slice value in every relaxed sublevel set.
The tolerance ranges over all positive extended-real values. -/
theorem partialInfProjection_univ_finiteSublevel_eq
    (F : X × Y → EReal) (level : ℝ) :
    {x | x ∈ {z | partialInfProjection Set.univ F z ≠ ⊤ ∧
        partialInfProjection Set.univ F z ≠ ⊥} ∧
      partialInfProjection Set.univ F x ≤ (level : EReal)} =
      {z | partialInfProjection Set.univ F z ≠ ⊤ ∧ partialInfProjection Set.univ F z ≠ ⊥} ∩
        ⋂ (ε : EReal) (_ : 0 < ε), ⋃ y : Y,
          {x | x ∈ {z | F (z, y) ≠ ⊤ ∧ F (z, y) ≠ ⊥} ∧ F (x, y) ≤ (level : EReal) + ε} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxdom, hlevel⟩
    refine ⟨hxdom, ?_⟩
    have happrox := (partialInfProjection_univ_le_iff F x level).mp hlevel
    intro ε hε
    by_cases hε_top : ε = ⊤
    · -- A fixed positive real tolerance gives a finite witness for the top tolerance.
      have hone : (0 : EReal) < ((1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr zero_lt_one
      obtain ⟨y, hy⟩ := happrox ((1 : ℝ) : EReal) hone
      refine ⟨y, mem_finite_slice_of_partialInfProjection_le (r := level + 1) hxdom ?_, ?_⟩
      · rwa [EReal.coe_add]
      · rw [hε_top, EReal.coe_add_top]
        exact le_top
    · have hε_bot : ε ≠ ⊥ := ne_of_gt (bot_le.trans_lt hε)
      lift ε to ℝ using ⟨hε_top, hε_bot⟩
      obtain ⟨y, hy⟩ := happrox (ε : EReal) hε
      refine ⟨y, mem_finite_slice_of_partialInfProjection_le (r := level + ε) hxdom ?_, hy⟩
      rwa [EReal.coe_add]
  · rintro ⟨hxdom, happrox⟩
    refine ⟨hxdom, (partialInfProjection_univ_le_iff F x level).mpr ?_⟩
    intro ε hε
    obtain ⟨y, _, hy⟩ := happrox ε hε
    exact ⟨y, hy⟩

/-- A finite constrained partial infimum comes from a nonempty fiber
whose real values are bounded below. -/
lemma fiber_value_set_nonempty_bddBelow_of_mem_dom
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X}
    (hx : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥}) :
    (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}).Nonempty ∧
      BddBelow (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) := by
  let S : Set ℝ := φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}
  constructor
  · -- An empty fiber would force the infimum to be `⊤`, contradicting finiteness.
    by_contra hS_nonempty
    have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_nonempty
    have htop : partialInfProjection Q (Real.toEReal ∘ φ) x = ⊤ := by
      rw [partialInfProjection_eq_sInf]
      simp [S, hS_empty, ← Set.image_image]
    exact hx.1 htop
  · -- If the real fiber values were not bounded below, the extended-real infimum would be `⊥`.
    by_contra hS_bddBelow
    have hbot : partialInfProjection Q (Real.toEReal ∘ φ) x = ⊥ := by
      rw [partialInfProjection_eq_sInf]
      calc
        sInf ((Real.toEReal ∘ φ) '' {z : X × Y | z ∈ Q ∧ z.1 = x}) =
            sInf (Real.toEReal '' S) :=
          congrArg sInf (Set.image_image Real.toEReal φ {z | z ∈ Q ∧ z.1 = x}).symm
        _ = ⊥ := EReal.sInf_image_coe_eq_bot_of_not_bddBelow hS_bddBelow
    exact hx.2 hbot

/-- At a point where the constrained partial infimum is finite, its canonical real part agrees
with the infimum of the real fiber values. -/
theorem extendedRealRealPart_partialInfProjection_eq_sInf
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X}
    (hx : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥}) :
    extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) x =
      sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) := by
  let S : Set ℝ := φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}
  obtain ⟨hS_nonempty, hS_bddBelow⟩ :=
    fiber_value_set_nonempty_bddBelow_of_mem_dom hx
  -- Transport the real infimum across the order embedding `ℝ ↪ EReal`.
  have hS_glb : IsGLB S (sInf S) := Real.isGLB_sInf hS_nonempty hS_bddBelow
  have hS_glb' : IsGLB (Real.toEReal '' S) ((sInf S : ℝ) : EReal) := by
    refine ⟨?_, ?_⟩
    · rintro z ⟨y, hy, rfl⟩
      exact_mod_cast hS_glb.1 hy
    · intro z hz
      by_cases hz_bot : z = ⊥
      · simp [hz_bot]
      · have hz_top : z ≠ ⊤ := by
          rcases hS_nonempty with ⟨y, hy⟩
          have hz_le : z ≤ (y : EReal) := hz ⟨y, hy, rfl⟩
          intro hz_eq_top
          rw [hz_eq_top] at hz_le
          simp at hz_le
        lift z to ℝ using ⟨hz_top, hz_bot⟩ with z_real
        have hz_real : ∀ y ∈ S, z_real ≤ y := by
          intro y hy
          exact_mod_cast (hz ⟨y, hy, rfl⟩)
        exact_mod_cast hS_glb.2 hz_real
  have hψ :
      partialInfProjection Q (Real.toEReal ∘ φ) x = ((sInf S : ℝ) : EReal) := by
    rw [partialInfProjection_eq_sInf]
    calc
      sInf ((Real.toEReal ∘ φ) '' {z : X × Y | z ∈ Q ∧ z.1 = x}) =
          sInf (Real.toEReal '' S) := by
            simp [S, ← Set.image_image]
      _ = ((sInf S : ℝ) : EReal) := by
            exact hS_glb'.csInf_eq (hS_nonempty.image Real.toEReal)
  -- Read the `EReal` identity back through the real-part coercion identity.
  apply EReal.coe_injective
  calc
    (((extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) x : ℝ) : EReal)) =
        partialInfProjection Q (Real.toEReal ∘ φ) x :=
      coe_extendedRealRealPart hx
    _ = ((sInf S : ℝ) : EReal) := hψ
    _ = (((sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) : ℝ) : ℝ) : EReal) := by
      simp [S]

private theorem pairFiber_image_eq_secondFiber_image
    {α : Type w} (Q : Set (X × Y)) (φ : X × Y → α) (x : X) :
    φ '' {z : X × Y | z ∈ Q ∧ z.1 = x} =
      (fun y : Y ↦ φ (x, y)) '' {y | (x, y) ∈ Q} := by
  ext r
  constructor
  · rintro ⟨⟨x', y⟩, hz, rfl⟩
    rcases hz with ⟨hxy, rfl⟩
    exact ⟨y, hxy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(x, y), ⟨hy, rfl⟩, rfl⟩

/-- If the constrained partial infimum of the real objective `φ` is finite at `x`, its real
part equals the real infimum of `φ (x, y)` over the feasible second-coordinate slice
`{y | (x, y) ∈ Q}`. -/
theorem partialInfProjection_realPart_eq_sInf_slice
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X}
    (hx : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥}) :
    extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) x =
      sInf ((fun y : Y ↦ φ (x, y)) '' {y | (x, y) ∈ Q}) := by
  rw [extendedRealRealPart_partialInfProjection_eq_sInf hx]
  rw [pairFiber_image_eq_secondFiber_image Q φ x]

/-- Every finite fiber infimum admits a feasible point whose value is
strictly below the fiberwise infimum plus `ε`, for every positive `ε`. -/
lemma exists_fiber_value_lt_sInf_add
    {Q : Set (X × Y)} {φ : X × Y → ℝ} {x : X} {ε : ℝ}
    (hx : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥}) (hε : 0 < ε) :
    ∃ z : X × Y, z ∈ Q ∧ z.1 = x ∧
      φ z < sInf (φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}) + ε := by
  let S : Set ℝ := φ '' {z : X × Y | z ∈ Q ∧ z.1 = x}
  obtain ⟨hS_nonempty, -⟩ :=
    fiber_value_set_nonempty_bddBelow_of_mem_dom hx
  -- Choose a fiber value strictly below the infimum plus `ε`.
  obtain ⟨r, hrS, hrlt⟩ := exists_lt_of_csInf_lt hS_nonempty (lt_add_of_pos_right (sInf S) hε)
  rcases hrS with ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, hz.2, by simpa [S] using hrlt⟩

section RealConvex

variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Y] [Module ℝ Y]

/-- The real part of the constrained partial infimum satisfies the Jensen inequality when the
infimum is finite at both endpoints and their convex combination. -/
lemma partialInfProjection_jensen_of_mem_dom
    {Q : Set (X × Y)} {φ : X × Y → ℝ}
    (hQ : Convex ℝ Q) (hφ : ConvexOn ℝ Q φ)
    {x y : X} {a b : ℝ}
    (hx : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥})
    (hy : y ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥})
    (hz : a • x + b • y ∈ {z | partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊤ ∧
      partialInfProjection Q (Real.toEReal ∘ φ) z ≠ ⊥})
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) (a • x + b • y) ≤
      a * extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) x +
        b * extendedRealRealPart (partialInfProjection Q (Real.toEReal ∘ φ)) y := by
  let ψ : X → EReal := partialInfProjection Q (Real.toEReal ∘ φ)
  let z : X := a • x + b • y
  -- Work with an arbitrary `ε > 0`, build approximate minimizers at the endpoints, and then
  -- remove `ε` at the end.
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨zx, hzxQ, hzx1, hzxlt⟩ :=
    exists_fiber_value_lt_sInf_add hx hε
  obtain ⟨zy, hzyQ, hzy1, hzylt⟩ :=
    exists_fiber_value_lt_sInf_add hy hε
  let mz : X × Y := a • zx + b • zy
  have hmQ : mz ∈ Q := by
    dsimp [mz]
    exact hQ hzxQ hzyQ ha hb hab
  have hm1 : mz.1 = z := by
    dsimp [mz, z]
    simp [hzx1, hzy1]
  have hψ_le : ψ z ≤ (φ mz : EReal) := by
    -- The convex combination of the two near minimizers is a feasible candidate above `z`.
    dsimp [ψ, z, mz]
    exact sInf_le ⟨a • zx + b • zy, ⟨hmQ, hm1⟩, rfl⟩
  have hφ_le : φ mz ≤ a * φ zx + b * φ zy := by
    -- Convexity of `φ` gives the key Jensen step on the product space.
    dsimp [mz]
    simpa [smul_eq_mul] using hφ.2 hzxQ hzyQ ha hb hab
  have hx_mul :
      a * φ zx ≤ a * (sInf (φ '' {w : X × Y | w ∈ Q ∧ w.1 = x}) + ε) := by
    exact mul_le_mul_of_nonneg_left hzxlt.le ha
  have hy_mul :
      b * φ zy ≤ b * (sInf (φ '' {w : X × Y | w ∈ Q ∧ w.1 = y}) + ε) := by
    exact mul_le_mul_of_nonneg_left hzylt.le hb
  have hmid_le :
      ψ z ≤
        ((a * extendedRealRealPart ψ x + b * extendedRealRealPart ψ y + ε : ℝ) : EReal) := by
    calc
      ψ z ≤ (φ mz : EReal) := hψ_le
      _ ≤ ((a * φ zx + b * φ zy : ℝ) : EReal) := by
            exact_mod_cast hφ_le
      _ ≤ ((a * (sInf (φ '' {w : X × Y | w ∈ Q ∧ w.1 = x}) + ε) +
            b * (sInf (φ '' {w : X × Y | w ∈ Q ∧ w.1 = y}) + ε) : ℝ) : EReal) := by
            exact_mod_cast (add_le_add hx_mul hy_mul)
      _ = ((a * extendedRealRealPart ψ x + b * extendedRealRealPart ψ y + ε : ℝ) : EReal) := by
            rw [extendedRealRealPart_partialInfProjection_eq_sInf hx,
              extendedRealRealPart_partialInfProjection_eq_sInf hy]
            congr 1
            ring_nf
            nlinarith [hab]
  -- Translate the `EReal` estimate back to the finite real part at the midpoint.
  simpa [ψ, z] using (extendedRealRealPart_le_iff hz).2 hmid_le

omit [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y] in
/-- A finite constrained partial infimum must come from a nonempty
feasible fiber. -/
lemma exists_feasible_of_mem_dom_partialInfProjection
    {Q : Set (X × Y)} {φ : X × Y → EReal} {x : X}
    (hx : x ∈ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥}) :
    ∃ y : Y, (x, y) ∈ Q := by
  -- An empty feasible fiber would make the constrained infimum equal to `⊤`.
  by_contra hfeasible
  have hfiber_empty : {z : X × Y | z ∈ Q ∧ z.1 = x} = ∅ := by
    ext z
    rcases z with ⟨zx, zy⟩
    constructor
    · intro hz
      have hzQ : (x, zy) ∈ Q := by
        rw [← hz.2]
        exact hz.1
      exact False.elim <| hfeasible ⟨zy, hzQ⟩
    · intro hz
      simp at hz
  have htop : partialInfProjection Q φ x = ⊤ := by
    rw [partialInfProjection_eq_sInf]
    simp [hfiber_empty]
  exact hx.1 htop

omit [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y] in
/-- If the objective is finite on `Q`, coercing its real part back to `EReal` leaves the constrained
partial infimum unchanged. -/
lemma partialInfProjection_eq_toEReal_extendedRealRealPart
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQdom : Q ⊆ {z | φ z ≠ ⊤ ∧ φ z ≠ ⊥}) :
    partialInfProjection Q φ =
      partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) := by
  -- The objective is finite at every feasible point, so the fiber image sets agree.
  funext x
  rw [partialInfProjection_eq_sInf, partialInfProjection_eq_sInf]
  congr 1
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    simpa using (coe_extendedRealRealPart (f := φ) (x := z) (hQdom hz.1))
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    simpa using (coe_extendedRealRealPart (f := φ) (x := z) (hQdom hz.1)).symm

/-- For convex `Q`, if every feasible fiber has finite infimum, then the finite-value domain of
the constrained partial infimum is convex. -/
lemma convex_dom_partialInfProjection
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQ : Convex ℝ Q)
    (hfinite :
      ∀ ⦃x : X⦄, (∃ y : Y, (x, y) ∈ Q) →
        x ∈ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥}) :
    Convex ℝ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥} := by
  -- Domain membership gives feasible endpoint fibers, and convexity of `Q` propagates them.
  intro x hx y hy a b ha hb hab
  rcases exists_feasible_of_mem_dom_partialInfProjection (Q := Q) (φ := φ) hx with ⟨yx, hyx⟩
  rcases exists_feasible_of_mem_dom_partialInfProjection (Q := Q) (φ := φ) hy with ⟨yy, hyy⟩
  apply hfinite
  refine ⟨a • yx + b • yy, ?_⟩
  simpa using hQ hyx hyy ha hb hab

/-- The real part of the constrained partial infimum is convex on its finite-value domain if
`Q` is convex, the objective's real part is convex on its finite-value domain, the objective
is finite on `Q`, and every feasible fiber has finite infimum. -/
theorem partialInfProjection_convexOn
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQ : Convex ℝ Q)
    (hφ : ConvexOn ℝ {z | φ z ≠ ⊤ ∧ φ z ≠ ⊥} (extendedRealRealPart φ))
    (hQdom : Q ⊆ {z | φ z ≠ ⊤ ∧ φ z ≠ ⊥})
    (hfinite :
      ∀ ⦃x : X⦄, (∃ y : Y, (x, y) ∈ Q) →
        x ∈ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥}) :
    ConvexOn ℝ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥}
      (extendedRealRealPart (partialInfProjection Q φ)) := by
  have hproj_eq :
      partialInfProjection Q φ =
        partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) :=
    partialInfProjection_eq_toEReal_extendedRealRealPart (Q := Q) (φ := φ) hQdom
  have hdom_conv : Convex ℝ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥} :=
    convex_dom_partialInfProjection (Q := Q) (φ := φ) hQ hfinite
  have hφQ : ConvexOn ℝ Q (extendedRealRealPart φ) := hφ.subset hQdom hQ
  refine ⟨hdom_conv, ?_⟩
  intro x hx y hy a b ha hb hab
  -- The convexity of the finite-value domain supplies the midpoint finiteness needed for Jensen.
  have hz :
      a • x + b • y ∈ {z | partialInfProjection Q φ z ≠ ⊤ ∧ partialInfProjection Q φ z ≠ ⊥} :=
    hdom_conv hx hy ha hb hab
  have hx' : x ∈ {z | partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊤ ∧
        partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊥} := by
    simpa only [hproj_eq] using hx
  have hy' : y ∈ {z | partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊤ ∧
        partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊥} := by
    simpa only [hproj_eq] using hy
  have hz' :
      a • x + b • y ∈ {z | partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊤ ∧
        partialInfProjection Q (Real.toEReal ∘ extendedRealRealPart φ) z ≠ ⊥} := by
    simpa only [hproj_eq] using hz
  -- Normalize to the finite real-part model on `Q` and reuse the existing real-valued Jensen step.
  simpa only [hproj_eq, smul_eq_mul] using
    (partialInfProjection_jensen_of_mem_dom
      (Q := Q) (φ := extendedRealRealPart φ) hQ hφQ hx' hy' hz' ha hb hab)

end RealConvex

end

/-- A convex set in a product with `ℝ` contains the coordinatewise convex combination
of any two of its points. -/
lemma Convex.prod_mk_combo_mem {X : Type*} [AddCommMonoid X] [Module ℝ X] {F : Set ((X) × Real)} (hF : Convex ℝ F)
    {x y : X} {μ ν : Real} {a b : Real}
    (hx : (x, μ) ∈ F) (hy : (y, ν) ∈ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • x + b • y, a * μ + b * ν) ∈ F := by
  have hcombo : a • (x, μ) + b • (y, ν) ∈ F := hF hx hy ha hb hab
  simpa [smul_eq_mul] using hcombo

/-- If every fiber is nonempty and bounded below, the inf-section is convex. -/
lemma convexOn_inf_section_of_convex_of_nonempty_bddBelow {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {F : Set ((X) × Real)} (hF : Convex ℝ F)
    (hne : ∀ x, Set.Nonempty { μ : ℝ | (x, μ) ∈ F })
    (hbdd : ∀ x, BddBelow { μ : ℝ | (x, μ) ∈ F }) :
    ConvexOn ℝ (Set.univ : Set (X))
      (fun x => sInf { μ : ℝ | (x, μ) ∈ F }) := by
  classical
  refine (convexOn_iff_forall_pos).2 ?_
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  refine le_of_forall_pos_lt_add ?_
  intro ε hε
  set Fx : Set ℝ := { μ : ℝ | (x, μ) ∈ F }
  set Fy : Set ℝ := { μ : ℝ | (y, μ) ∈ F }
  set Fxy : Set ℝ := { μ : ℝ | (a • x + b • y, μ) ∈ F }
  have hneFx : Fx.Nonempty := by simpa [Fx] using hne x
  have hneFy : Fy.Nonempty := by simpa [Fy] using hne y
  have hμexists :
      ∃ μ, (x, μ) ∈ F ∧ μ < sInf Fx + ε := by
    have hlt : sInf Fx < sInf Fx + ε := lt_add_of_pos_right _ hε
    exact exists_lt_of_csInf_lt hneFx hlt
  have hνexists :
      ∃ ν, (y, ν) ∈ F ∧ ν < sInf Fy + ε := by
    have hlt : sInf Fy < sInf Fy + ε := lt_add_of_pos_right _ hε
    exact exists_lt_of_csInf_lt hneFy hlt
  rcases hμexists with ⟨μ, hμF, hμlt⟩
  rcases hνexists with ⟨ν, hνF, hνlt⟩
  have hcombo' := hF.prod_mk_combo_mem hμF hνF ha.le hb.le hab
  have hcombo'' : a * μ + b * ν ∈ Fxy := by
    simpa [Fxy] using hcombo'
  have hle : sInf Fxy ≤ a * μ + b * ν := by
    have hbdd' : BddBelow Fxy := by
      simpa [Fxy] using hbdd (a • x + b • y)
    exact csInf_le hbdd' hcombo''
  have hμlt' : a * μ < a * (sInf Fx + ε) := by
    exact mul_lt_mul_of_pos_left hμlt ha
  have hνlt' : b * ν < b * (sInf Fy + ε) := by
    exact mul_lt_mul_of_pos_left hνlt hb
  have hlt_sum : a * μ + b * ν < a * (sInf Fx + ε) + b * (sInf Fy + ε) := by
    exact add_lt_add hμlt' hνlt'
  have hlt_sum' :
      a * (sInf Fx + ε) + b * (sInf Fy + ε) =
        a * sInf Fx + b * sInf Fy + ε := by
    calc
      a * (sInf Fx + ε) + b * (sInf Fy + ε) =
          a * sInf Fx + b * sInf Fy + (a + b) * ε := by ring
      _ = a * sInf Fx + b * sInf Fy + ε := by simp [hab]
  have hlt : a * μ + b * ν < a * sInf Fx + b * sInf Fy + ε := by
    simpa [hlt_sum'] using hlt_sum
  have hlt' : sInf Fxy < a * sInf Fx + b * sInf Fy + ε := lt_of_le_of_lt hle hlt
  simpa [Fx, Fy, Fxy] using hlt'

/-- From a strict upper bound on the `EReal`-infimum of a fiber, pick a real point below it. -/
lemma exists_fiber_lt_of_sInf_lt_ereal {X : Type*} {F : Set ((X) × Real)}
    {x : X} {α : Real}
    (h :
      sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ F }) < (α : EReal)) :
    ∃ μ, (x, μ) ∈ F ∧ (μ : EReal) < (α : EReal) := by
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact ⟨μ, hμ, hlt⟩

/-- Two strict real bounds on extended-real vertical infima give their weighted strict bound
on the intermediate fiber for a weight strictly between zero and one. -/
lemma strict_ineq_inf_section_ereal {X : Type*} [AddCommMonoid X] [Module ℝ X] {F : Set ((X) × Real)}
    (hF : Convex ℝ F) {x y : X} {α β t : Real}
    (hfx :
      sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ F }) < (α : EReal))
    (hfy :
      sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (y, μ) ∈ F }) < (β : EReal))
    (ht0 : 0 < t) (ht1 : t < 1) :
    sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | ((1 - t) • x + t • y, μ) ∈ F }) <
      ((1 - t : Real) : EReal) * (α : EReal) + ((t : Real) : EReal) * (β : EReal) := by
  classical
  rcases exists_fiber_lt_of_sInf_lt_ereal (F := F) (x := x) (α := α) hfx with
    ⟨μ, hμF, hμltE⟩
  rcases exists_fiber_lt_of_sInf_lt_ereal (F := F) (x := y) (α := β) hfy with
    ⟨ν, hνF, hνltE⟩
  have hcombo := hF.prod_mk_combo_mem hμF hνF (sub_nonneg.mpr ht1.le) ht0.le
    (show 1 - t + t = 1 by ring)
  have hle : sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ |
      ((1 - t) • x + t • y, μ) ∈ F}) ≤ (((1 - t) * μ + t * ν : ℝ) : EReal) :=
    sInf_le ⟨_, hcombo, rfl⟩
  refine hle.trans_lt ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact ereal_convex_combo_lt_of_lt (EReal.coe_lt_coe_iff.mp hμltE)
    (EReal.coe_lt_coe_iff.mp hνltE) ht0 ht1

/-- The extended-real infimum of the real heights in each vertical fiber of a convex
set has a convex real epigraph. Empty fibers contribute `⊤`. -/
theorem is_convex_function_sInf_real_fiber {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {F : Set (X × ℝ)} (hF : Convex ℝ F) :
    is_convex_function
      (fun x => sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (x, μ) ∈ F})) := by
  rw [is_convex_function_iff_convex_real_epigraph, convex_iff_add_mem]
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  change sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (x, μ) ∈ F}) ≤ (r : EReal) at hx
  change sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (y, μ) ∈ F}) ≤ (s : EReal) at hy
  change sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (a • x + b • y, μ) ∈ F}) ≤
    ((a * r + b * s : ℝ) : EReal)
  apply ereal_le_coe_of_forall_pos_add
  intro ε hε
  obtain ⟨μ, hμ, hμr⟩ := exists_fiber_lt_of_sInf_lt_ereal
    (hx.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hε)))
  obtain ⟨ν, hν, hνs⟩ := exists_fiber_lt_of_sInf_lt_ereal
    (hy.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right s hε)))
  have hle : sInf ((fun z : ℝ => (z : EReal)) '' {z : ℝ |
      (a • x + b • y, z) ∈ F}) ≤ ((a * μ + b * ν : ℝ) : EReal) :=
    sInf_le ⟨_, hF.prod_mk_combo_mem hμ hν ha hb hab, rfl⟩
  refine hle.trans ?_
  apply EReal.coe_le_coe_iff.mpr
  have hμ' := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp hμr).le ha
  have hν' := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp hνs).le hb
  calc
    a * μ + b * ν ≤ a * (r + ε) + b * (s + ε) := add_le_add hμ' hν'
    _ = a * r + b * s + ε := by
      calc
        a * (r + ε) + b * (s + ε) = a * r + b * s + (a + b) * ε := by ring
        _ = a * r + b * s + ε := by rw [hab, one_mul]

open scoped Pointwise in
/-- The vertical infimum of a set closed under positive real scaling is positively homogeneous. -/
lemma posHom_of_inf_section_of_cone {X : Type*} [MulAction ℝ X] {F : Set (X × ℝ)}
    (hcone : ∀ t : ℝ, 0 < t → Set.image (fun p : X × ℝ => t • p) F ⊆ F) :
    PositivelyHomogeneous (fun x =>
      sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (x, μ) ∈ F})) := by
  intro x t ht
  have hfiber : {μ : ℝ | (t • x, μ) ∈ F} = t • {μ : ℝ | (x, μ) ∈ F} := by
    ext μ
    constructor
    · intro hμ
      have hp := hcone t⁻¹ (inv_pos.mpr ht) ⟨(t • x, μ), hμ, rfl⟩
      refine ⟨t⁻¹ • μ, ?_, smul_inv_smul₀ ht.ne' μ⟩
      change (t⁻¹ • (t • x), t⁻¹ • μ) ∈ F at hp
      rwa [inv_smul_smul₀ ht.ne'] at hp
    · rintro ⟨ν, hν, rfl⟩
      exact hcone t ht ⟨(x, ν), hν, rfl⟩
  change sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (t • x, μ) ∈ F}) =
    t • sInf ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | (x, μ) ∈ F})
  rw [hfiber, EReal.real_smul_def, sInf_image_real_smul ht]

/-- For `ε > 0`, there is a point in `C` whose translate is `ε`-close above the infimum. -/
private lemma exists_mem_lt_sInf_image_add {E : Type*} [AddCommMonoid E] {f : (E) → Real} {C : Set (E)}
    (hCne : C.Nonempty) (x : E) {ε : Real} (hε : 0 < ε) :
    ∃ y ∈ C, f (y + x) < sInf (f '' ((fun y => y + x) '' C)) + ε := by
  classical
  set S : Set Real := f '' ((fun y => y + x) '' C)
  have hSne : S.Nonempty := by
    exact (hCne.image (fun y => y + x)).image f
  rcases Real.lt_sInf_add_pos (s := S) hSne hε with ⟨v, hvS, hvlt⟩
  rcases hvS with ⟨u, hu, rfl⟩
  rcases hu with ⟨y, hyC, rfl⟩
  refine ⟨y, hyC, ?_⟩
  simpa [S] using hvlt

/-- The pointwise infimum of translates of a convex function over a nonempty convex set
is convex when each translated set of values is bounded below. -/
lemma convexOn_sInf_image_add_of_bddBelow {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : (E) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (E)) f) {C : Set (E)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hbdd : ∀ x, BddBelow (f '' ((fun y => y + x) '' C))) :
    ConvexOn ℝ (Set.univ : Set (E))
      (fun x => sInf (f '' ((fun y => y + x) '' C))) := by
  refine ⟨convex_univ, ?_⟩
  intro x1 _ x2 _ a b ha hb hab
  -- Use an `ε`-approximation argument at `x1` and `x2`.
  refine le_of_forall_pos_lt_add ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_mem_lt_sInf_image_add (f := f) (C := C) hCne x1 hε2 with ⟨y1, hy1C, hy1lt⟩
  rcases exists_mem_lt_sInf_image_add (f := f) (C := C) hCne x2 hε2 with ⟨y2, hy2C, hy2lt⟩
  set y : E := a • y1 + b • y2
  have hyC : y ∈ C := hCconv hy1C hy2C ha hb hab
  set z : E := a • x1 + b • x2
  have hyz :
      y + z = a • (y1 + x1) + b • (y2 + x2) := by
    simp only [y, z, smul_add]
    ac_rfl
  have hzmem :
      f (y + z) ∈ f '' ((fun t => t + z) '' C) := by
    refine ⟨y + z, ?_, rfl⟩
    exact ⟨y, hyC, rfl⟩
  have hsz_le : sInf (f '' ((fun t => t + z) '' C)) ≤ f (y + z) :=
    csInf_le (hbdd z) hzmem
  have hf_le :
      f (y + z) ≤ a * f (y1 + x1) + b * f (y2 + x2) := by
    have hf' :=
      hf.2 (by trivial : y1 + x1 ∈ (Set.univ : Set (E)))
        (by trivial : y2 + x2 ∈ (Set.univ : Set (E))) ha hb hab
    -- Rewrite `y + z` into the required convex combination and scalar actions as multiplication.
    simpa [hyz, smul_eq_mul] using hf'
  have hz_le :
      sInf (f '' ((fun t => t + z) '' C)) ≤ a * f (y1 + x1) + b * f (y2 + x2) :=
    le_trans hsz_le hf_le
  have hx1le : f (y1 + x1) ≤ sInf (f '' ((fun t => t + x1) '' C)) + ε / 2 :=
    le_of_lt hy1lt
  have hx2le : f (y2 + x2) ≤ sInf (f '' ((fun t => t + x2) '' C)) + ε / 2 :=
    le_of_lt hy2lt
  have hmul1 :
      a * f (y1 + x1) ≤ a * (sInf (f '' ((fun t => t + x1) '' C)) + ε / 2) :=
    mul_le_mul_of_nonneg_left hx1le ha
  have hmul2 :
      b * f (y2 + x2) ≤ b * (sInf (f '' ((fun t => t + x2) '' C)) + ε / 2) :=
    mul_le_mul_of_nonneg_left hx2le hb
  have hadd :
      a * f (y1 + x1) + b * f (y2 + x2) ≤
        a * (sInf (f '' ((fun t => t + x1) '' C)) + ε / 2) +
          b * (sInf (f '' ((fun t => t + x2) '' C)) + ε / 2) :=
    add_le_add hmul1 hmul2
  have hεbound :
      a * (sInf (f '' ((fun t => t + x1) '' C)) + ε / 2) +
          b * (sInf (f '' ((fun t => t + x2) '' C)) + ε / 2) =
        (a * sInf (f '' ((fun t => t + x1) '' C)) +
            b * sInf (f '' ((fun t => t + x2) '' C))) +
          ε / 2 := by
    -- Expand and use `a + b = 1`.
    calc
      a * (sInf (f '' ((fun t => t + x1) '' C)) + ε / 2) +
          b * (sInf (f '' ((fun t => t + x2) '' C)) + ε / 2) =
          (a * sInf (f '' ((fun t => t + x1) '' C)) +
              b * sInf (f '' ((fun t => t + x2) '' C))) +
            (a + b) * (ε / 2) := by
            ring
      _ = (a * sInf (f '' ((fun t => t + x1) '' C)) +
              b * sInf (f '' ((fun t => t + x2) '' C))) +
            ε / 2 := by
            simp [hab]
  have hz_le' :
      sInf (f '' ((fun t => t + z) '' C)) ≤
        (a * sInf (f '' ((fun t => t + x1) '' C)) + b * sInf (f '' ((fun t => t + x2) '' C))) +
          ε / 2 := by
    have := le_trans hz_le (le_trans hadd (le_of_eq hεbound))
    simpa using this
  have hlt :
      (a * sInf (f '' ((fun t => t + x1) '' C)) + b * sInf (f '' ((fun t => t + x2) '' C))) +
          ε / 2 <
        (a * sInf (f '' ((fun t => t + x1) '' C)) + b * sInf (f '' ((fun t => t + x2) '' C))) +
          ε := by
    -- `ε/2 < ε` since `ε > 0`.
    have hhalf : ε / 2 < ε := by linarith
    exact add_lt_add_right hhalf
      (a * sInf (f '' ((fun t => t + x1) '' C)) + b * sInf (f '' ((fun t => t + x2) '' C)))
  exact lt_of_le_of_lt hz_le' hlt


/-- In a finite-dimensional real normed space, taking the infimum of an everywhere convex
real-valued function on translates of a fixed nonempty convex set gives a convex and
continuous function if the values on each translate are bounded below. -/
theorem convexOn_continuous_sInf_image_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {C : Set E}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hbdd : ∀ x, BddBelow (f '' ((fun y => y + x) '' C))) :
    (let h : E → ℝ := fun x => sInf (f '' ((fun y => y + x) '' C))
    ConvexOn ℝ Set.univ h ∧ Continuous h) := by
  have hh := convexOn_sInf_image_add_of_bddBelow hf hCne hCconv hbdd
  exact ⟨hh, continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)⟩
