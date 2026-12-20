/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Continuity along lines within a set

The line tests restrict a map to lines through a given point and keep only
parameters for which the line stays in the domain. Tests can apply to the
whole map or to each coordinate of a Euclidean-valued map. The module gives
epsilon-delta characterizations for directional hemicontinuity and coordinate
semicontinuity, and derives the continuity tests from ordinary continuity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 1.
-/

@[expose] public section

open scoped Topology

section AlongLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `AlongLineWithinAt P D F x` means that `x ∈ D` and `F` satisfies the within-set test
`P` at zero along every line through `x`, restricted to parameters for which the line lies in `D`. -/
def AlongLineWithinAt
    {G : Type*}
    (P : (ℝ → G) → Set ℝ → ℝ → Prop)
    (D : Set E)
    (F : E → G)
    (x : E) : Prop :=
  x ∈ D ∧
    ∀ d : E, P (fun t ↦ F (x + t • d)) {t : ℝ | x + t • d ∈ D} 0

/-- Classical decidability of `AlongLineWithinAt` for a given test, domain, function and point. -/
noncomputable def AlongLineWithinAt.decideClassically
    {G : Type*}
    (P : (ℝ → G) → Set ℝ → ℝ → Prop)
    (D : Set E)
    (F : E → G)
    (x : E) :
    Decidable (AlongLineWithinAt P D F x) :=
  Classical.propDecidable _

/-- The linewise test holds exactly when the point lies in the domain and the test holds
at zero along each restricted line. -/
theorem alongLineWithinAt_iff
    {G : Type*}
    (P : (ℝ → G) → Set ℝ → ℝ → Prop)
    (D : Set E)
    (F : E → G)
    (x : E) :
    AlongLineWithinAt P D F x ↔
      x ∈ D ∧
        ∀ d : E, P (fun t ↦ F (x + t • d)) {t : ℝ | x + t • d ∈ D} 0 :=
  Iff.rfl

/-- `AlongLineWithinAt` records that `x ∈ D`. -/
theorem AlongLineWithinAt.mem
    {G : Type*}
    {P : (ℝ → G) → Set ℝ → ℝ → Prop}
    {D : Set E}
    {F : E → G}
    {x : E}
    (h : AlongLineWithinAt P D F x) :
    x ∈ D :=
  h.1

end AlongLine

section Directional

variable {n m : ℕ}

/-- `AlongLineCoordWithinAt P D F x` means that `x ∈ D` and every coordinate of `F`
satisfies the scalar within-set test `P` at zero along every line through `x`, restricted to
parameters for which the line lies in `D`. -/
def AlongLineCoordWithinAt
    (P : (ℝ → ℝ) → Set ℝ → ℝ → Prop)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ D ∧
    ∀ d : EuclideanSpace ℝ (Fin n), ∀ i : Fin m,
      P (fun t ↦ F (x + t • d) i) {t : ℝ | x + t • d ∈ D} 0

/-- Classical decidability of `AlongLineCoordWithinAt` for a given test, domain, function and point. -/
noncomputable def AlongLineCoordWithinAt.decideClassically
    (P : (ℝ → ℝ) → Set ℝ → ℝ → Prop)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Decidable (AlongLineCoordWithinAt P D F x) :=
  Classical.propDecidable _

/-- The coordinatewise line test holds exactly when the point lies in the domain and each
coordinate satisfies the scalar test at zero along every restricted line. -/
theorem alongLineCoordWithinAt_iff
    (P : (ℝ → ℝ) → Set ℝ → ℝ → Prop)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    AlongLineCoordWithinAt P D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ i : Fin m,
          P (fun t ↦ F (x + t • d) i) {t : ℝ | x + t • d ∈ D} 0 :=
  Iff.rfl

/-- A Euclidean-valued map is directionally hemicontinuous within `D` at `x` when `x ∈ D`
and every line restriction through `x` is continuous at zero within the parameters in `D`. -/
abbrev DirectionalHemicontinuousWithinAt
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  AlongLineWithinAt ContinuousWithinAt D F x

/-- A predicate holds near zero within the admissible parameters of a line exactly when it
holds for all admissible parameters with sufficiently small absolute value. -/
private lemma withinLineNeighborhood_iff_existsDelta
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (x d : EuclideanSpace ℝ (Fin n))
    (P : ℝ → Prop) :
    {t : ℝ | P t} ∈ 𝓝[{t : ℝ | x + t • d ∈ D}] 0 ↔
      ∃ δ > 0, ∀ t : ℝ, |t| < δ → x + t • d ∈ D → P t := by
  constructor
  · intro hP
    -- Unpack the within-neighborhood into a metric ball around `0`.
    rcases Metric.mem_nhdsWithin_iff.mp hP with ⟨δ, hδ, hδP⟩
    refine ⟨δ, hδ, ?_⟩
    intro t ht hmem
    exact hδP ⟨by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using ht, hmem⟩
  · rintro ⟨δ, hδ, hP⟩
    -- Repackage the explicit `δ` control back into a within-neighborhood.
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
    intro t ht
    exact hP t (by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using ht.1) ht.2

/-- Finitely many upper semicontinuous coordinates
satisfy one eventual bound `∀ i, g i z < g i a + ε`. -/
private lemma upperSemicontinuousWithinAt_forall_eventually_lt_add
    {α : Type*} [TopologicalSpace α]
    {s : Set α}
    {a : α}
    (g : Fin m → α → ℝ)
    (hg : ∀ i : Fin m, UpperSemicontinuousWithinAt (g i) s a) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[s] a, ∀ i : Fin m, g i z < g i a + ε := by
  intro ε hε
  -- Combine the coordinatewise eventual estimates into one finite conjunction.
  rw [Filter.eventually_all]
  intro i
  exact (upperSemicontinuousWithinAt_iff.mp (hg i)) _ (lt_add_of_pos_right _ hε)

/-- Finitely many lower semicontinuous coordinates
satisfy one eventual bound `∀ i, g i a - ε < g i z`. -/
private lemma lowerSemicontinuousWithinAt_forall_eventually_sub_lt
    {α : Type*} [TopologicalSpace α]
    {s : Set α}
    {a : α}
    (g : Fin m → α → ℝ)
    (hg : ∀ i : Fin m, LowerSemicontinuousWithinAt (g i) s a) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[s] a, ∀ i : Fin m, g i a - ε < g i z := by
  intro ε hε
  -- Combine the coordinatewise eventual estimates into one finite conjunction.
  rw [Filter.eventually_all]
  intro i
  exact (lowerSemicontinuousWithinAt_iff.mp (hg i)) _ (sub_lt_self _ hε)

/-- Directional hemicontinuity within `D` is equivalent to membership in `D` and the norm
bound `‖F (x + t • d) - F x‖ < ε` for sufficiently small admissible `t` in each direction. -/
theorem directionalHemicontinuousWithinAt_iff
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    DirectionalHemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ,
            |t| < δ → x + t • d ∈ D → ‖F (x + t • d) - F x‖ < ε := by
  simp only [DirectionalHemicontinuousWithinAt, alongLineWithinAt_iff]
  constructor
  · rintro ⟨hx, hcont⟩
    refine ⟨hx, ?_⟩
    intro d ε hε
    -- Convert continuity along the line to an eventual metric estimate near `t = 0`.
    have hEventualNorm :
        ∀ᶠ t in 𝓝[{t : ℝ | x + t • d ∈ D}] 0, ‖F (x + t • d) - F x‖ < ε := by
      simpa [zero_smul, add_zero, dist_eq_norm] using
        (Metric.continuousWithinAt_iff'.mp (hcont d)) ε hε
    -- Extract a concrete `δ` from the within-neighborhood statement.
    exact (withinLineNeighborhood_iff_existsDelta D x d
      (fun t ↦ ‖F (x + t • d) - F x‖ < ε)).mp hEventualNorm
  · rintro ⟨hx, hδ⟩
    refine ⟨hx, ?_⟩
    intro d
    -- Rebuild `ContinuousWithinAt` from the directional `ε`-`δ` control.
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    rcases hδ d ε hε with ⟨δ, hδpos, hbound⟩
    have hEventualNorm :
        ∀ᶠ t in 𝓝[{t : ℝ | x + t • d ∈ D}] 0, ‖F (x + t • d) - F x‖ < ε :=
      (withinLineNeighborhood_iff_existsDelta D x d
        (fun t ↦ ‖F (x + t • d) - F x‖ < ε)).mpr ⟨δ, hδpos, hbound⟩
    simpa [zero_smul, add_zero, dist_eq_norm] using hEventualNorm

/-- Upper directional semicontinuity within `D` requires `x ∈ D` and upper
semicontinuity of each coordinate along each line through `x` at zero within the
admissible parameters. -/
abbrev UpperDirectionalSemicontinuousWithinAt
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  AlongLineCoordWithinAt UpperSemicontinuousWithinAt D F x

/-- Upper directional semicontinuity within `D` is equivalent to membership in `D` and
the bound `F (x + t • d) i < F x i + ε` for all coordinates at a common radius
for each direction and each positive tolerance. -/
theorem upperDirectionalSemicontinuousWithinAt_iff
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    UpperDirectionalSemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ,
            |t| < δ → x + t • d ∈ D →
              ∀ i : Fin m, F (x + t • d) i < F x i + ε := by
  simp only [UpperDirectionalSemicontinuousWithinAt, alongLineCoordWithinAt_iff]
  constructor
  · rintro ⟨hx, hupper⟩
    refine ⟨hx, ?_⟩
    intro d ε hε
    -- Package the coordinatewise upper semicontinuity into one eventual `∀ i` bound.
    have hEventual :
        ∀ᶠ t in 𝓝[{t : ℝ | x + t • d ∈ D}] 0,
          ∀ i : Fin m, F (x + t • d) i < F x i + ε := by
      simpa [zero_smul, add_zero] using
        upperSemicontinuousWithinAt_forall_eventually_lt_add
          (g := fun i t ↦ F (x + t • d) i)
          (a := 0)
          (s := {t : ℝ | x + t • d ∈ D})
          (fun i ↦ hupper d i) ε hε
    -- Translate the eventual bound into a single directional `δ`.
    rcases (withinLineNeighborhood_iff_existsDelta D x d
      (fun t ↦ ∀ i : Fin m, F (x + t • d) i < F x i + ε)).mp hEventual with
      ⟨δ, hδpos, hbound⟩
    exact ⟨δ, hδpos, hbound⟩
  · rintro ⟨hx, hδ⟩
    refine ⟨hx, ?_⟩
    intro d i
    -- Recover coordinatewise upper semicontinuity from the shared directional `δ`.
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    have hε : 0 < y - F x i := by
      apply sub_pos.mpr
      simpa [zero_smul, add_zero] using hy
    rcases hδ d (y - F x i) hε with ⟨δ, hδpos, hbound⟩
    refine (withinLineNeighborhood_iff_existsDelta D x d
      (fun t ↦ F (x + t • d) i < y)).mpr ?_
    refine ⟨δ, hδpos, ?_⟩
    intro t ht hmem
    have hcoord := hbound t ht hmem i
    linarith

/-- Lower directional semicontinuity within `D` requires `x ∈ D` and lower
semicontinuity of each coordinate along each line through `x` at zero within the
admissible parameters. -/
abbrev LowerDirectionalSemicontinuousWithinAt
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  AlongLineCoordWithinAt LowerSemicontinuousWithinAt D F x

/-- Lower directional semicontinuity within `D` is equivalent to membership in `D` and
the bound `F x i - ε < F (x + t • d) i` for all coordinates at a common radius
for each direction and each positive tolerance. -/
theorem lowerDirectionalSemicontinuousWithinAt_iff
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    LowerDirectionalSemicontinuousWithinAt D F x ↔
      x ∈ D ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ∀ ε > 0,
          ∃ δ > 0, ∀ t : ℝ,
            |t| < δ → x + t • d ∈ D →
              ∀ i : Fin m, F x i - ε < F (x + t • d) i := by
  simp only [LowerDirectionalSemicontinuousWithinAt, alongLineCoordWithinAt_iff]
  constructor
  · rintro ⟨hx, hlower⟩
    refine ⟨hx, ?_⟩
    intro d ε hε
    -- Package the coordinatewise lower semicontinuity into one eventual `∀ i` bound.
    have hEventual :
        ∀ᶠ t in 𝓝[{t : ℝ | x + t • d ∈ D}] 0,
          ∀ i : Fin m, F x i - ε < F (x + t • d) i := by
      simpa [zero_smul, add_zero] using
        lowerSemicontinuousWithinAt_forall_eventually_sub_lt
          (g := fun i t ↦ F (x + t • d) i)
          (a := 0)
          (s := {t : ℝ | x + t • d ∈ D})
          (fun i ↦ hlower d i) ε hε
    -- Translate the eventual bound into a single directional `δ`.
    rcases (withinLineNeighborhood_iff_existsDelta D x d
      (fun t ↦ ∀ i : Fin m, F x i - ε < F (x + t • d) i)).mp hEventual with
      ⟨δ, hδpos, hbound⟩
    exact ⟨δ, hδpos, hbound⟩
  · rintro ⟨hx, hδ⟩
    refine ⟨hx, ?_⟩
    intro d i
    -- Recover coordinatewise lower semicontinuity from the shared directional `δ`.
    rw [lowerSemicontinuousWithinAt_iff]
    intro y hy
    have hε : 0 < F x i - y := by
      apply sub_pos.mpr
      simpa [zero_smul, add_zero] using hy
    rcases hδ d (F x i - y) hε with ⟨δ, hδpos, hbound⟩
    refine (withinLineNeighborhood_iff_existsDelta D x d
      (fun t ↦ y < F (x + t • d) i)).mpr ?_
    refine ⟨δ, hδpos, ?_⟩
    intro t ht hmem
    have hcoord := hbound t ht hmem i
    linarith

end Directional

section

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G]

/-- Continuity at a point implies continuity along every line through the point,
with unrestricted line parameters. -/
theorem alongLineWithinAt_univ_of_continuousAt
    (F : E → G) (x : E) (hF : ContinuousAt F x) :
    AlongLineWithinAt ContinuousWithinAt Set.univ F x := by
  refine ⟨by simp, ?_⟩
  intro d
  -- Compose continuity of `F` at `x` with the ambient line through `x`.
  have hline : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 := by
    fun_prop
  change ContinuousWithinAt (F ∘ fun t : ℝ ↦ x + t • d) Set.univ 0
  simpa using
    (hF.comp_continuousWithinAt_of_eq hline.continuousWithinAt (by simp) :
      ContinuousWithinAt (F ∘ fun t : ℝ ↦ x + t • d) Set.univ 0)

/-- A function continuous on a set is continuous at each point of the set along
every line through that point, within the parameters that remain in the set. -/
lemma alongLineWithinAt_of_continuousOn
    {D : Set E} {F : E → G} {x : E}
    (hx : x ∈ D)
    (hcont : ContinuousOn F D) :
    AlongLineWithinAt ContinuousWithinAt D F x := by
  refine ⟨hx, ?_⟩
  intro d
  -- Compose ambient continuity on `D` with the line `t ↦ x + t • d`.
  have hline :
      ContinuousWithinAt
        (fun t : ℝ ↦ x + t • d)
        {t : ℝ | x + t • d ∈ D}
        0 := by
    fun_prop
  exact
    (hcont x hx).comp_of_eq hline (by intro t ht; exact ht) (by simp)

end
