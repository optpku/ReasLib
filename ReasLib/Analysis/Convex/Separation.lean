/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Intrinsic
import ReasLib.LinearAlgebra.AffineMap
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Analysis.InnerProductSpace.OrientedHyperplane
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.Sequences

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convex.MinkowskiSum
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

/-!
# Separation and support of convex sets

A closed convex set and an exterior point can be strictly separated by a
continuous linear functional. In real Hilbert spaces the module expresses
separation through inner products, gives conditions for a positive gap
between two convex sets, and proves weak separation of disjoint nonempty
closed convex sets in finite dimension.

Further results construct affine separators at points of the intrinsic
frontier and supporting inequalities at graph points of convex epigraphs.
The closed convex hull is represented as the intersection of the
halfspaces determined by its support function.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapters 3 and 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 1.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty closed convex set in a real normed space and a point outside it can be
strictly separated by a nonzero continuous linear functional. -/
public theorem strict_separation_closed_convex_point {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∃ α : ℝ, p y > α ∧ ∀ x ∈ C, p x ≤ α := by
  obtain ⟨p, α, hpC, hpy⟩ := geometric_hahn_banach_closed_point hC_convex hC_closed hy
  obtain ⟨x₀, hx₀⟩ := hC_nonempty
  refine ⟨p, ?_, α, hpy, fun x hx ↦ (hpC x hx).le⟩
  intro hp0
  have hx₀_lt : (0 : ℝ) < α := by simpa [hp0] using hpC x₀ hx₀
  have hα_lt : α < 0 := by simpa [hp0] using hpy
  exact (not_lt_of_ge hx₀_lt.le hα_lt).elim

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex set in a finite-dimensional real normed space admits a nonzero continuous
linear functional bounded above on the set by its value at any point outside the interior. -/
public theorem supporting_hyperplane_of_not_mem_interior {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_convex : Convex ℝ C) (hy : y ∉ interior C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ C, p x ≤ p y := by
  by_cases hCint : (interior C).Nonempty
  · exact geometric_hahn_banach_of_nonempty_interior_point hC_convex hy hCint
  · let A : AffineSubspace ℝ E := affineSpan ℝ C
    have hA_nonempty : (A : Set E).Nonempty := by
      rcases hC_nonempty with ⟨x, hx⟩
      exact ⟨x, by simpa [A] using subset_affineSpan ℝ C hx⟩
    by_cases hyA : y ∈ A
    · have hdir_ne_top : A.direction ≠ (⊤ : Submodule ℝ E) := by
        intro hdir
        have htop : A = (⊤ : AffineSubspace ℝ E) :=
          (AffineSubspace.direction_eq_top_iff_of_nonempty hA_nonempty).1 hdir
        exact hCint ((hC_convex.interior_nonempty_iff_affineSpan_eq_top).2 (by simpa [A] using htop))
      have hann_ne_bot :
          A.direction.dualAnnihilator ≠ (⊥ : Submodule ℝ (Module.Dual ℝ E)) := by
        intro hann
        exact hdir_ne_top ((Submodule.dualAnnihilator_eq_bot_iff).1 hann)
      obtain ⟨φ, hφmem, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne_bot
      refine ⟨LinearMap.toContinuousLinearMap φ, ?_, ?_⟩
      · exact fun hzero ↦
          hφne ((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).injective hzero)
      · intro x hx
        have hxA : x ∈ A := by simpa [A] using subset_affineSpan ℝ C hx
        have hxy_dir : x - y ∈ A.direction := by
          simpa using A.vsub_mem_direction hxA hyA
        have hxy_zero : φ (x - y) = 0 :=
          (Submodule.mem_dualAnnihilator φ).1 hφmem _ hxy_dir
        have hxy_eq : φ x = φ y := sub_eq_zero.mp (by simpa using hxy_zero)
        simp [hxy_eq]
    · obtain ⟨p, α, hpA, hpy⟩ :=
        geometric_hahn_banach_closed_point A.convex A.closed_of_finiteDimensional hyA
      obtain ⟨x₀, hx₀⟩ := hC_nonempty
      refine ⟨p, ?_, fun x hx ↦ (hpA x (by simpa [A] using subset_affineSpan ℝ C hx)).le.trans hpy.le⟩
      intro hp0
      have h0lt : (0 : ℝ) < α := by
        simpa [A, hp0] using hpA x₀ (by simpa [A] using subset_affineSpan ℝ C hx₀)
      have hαlt : α < 0 := by
        simpa [hp0] using hpy
      exact (not_lt_of_ge h0lt.le hαlt).elim

/-- The graph point at zero of a convex real-valued function on a domain containing zero
admits a nonzero continuous linear functional supporting its epigraph from above. -/
lemma supportAtGraphPoint_of_convexEpigraph
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} (hφ : ConvexOn ℝ domP φ) (hzero_dom : (0 : P) ∈ domP) :
    ∃ L : StrongDual ℝ (P × ℝ), L ≠ 0 ∧
      ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0) := by
  let S : Set (P × ℝ) := {p | p.1 ∈ domP ∧ φ p.1 ≤ p.2}
  have hS_nonempty : S.Nonempty := by
    -- The point one unit above the graph is always in the epigraph.
    refine ⟨(0, φ 0 + 1), ?_⟩
    exact ⟨hzero_dom, by linarith⟩
  have hS_convex : Convex ℝ S := by
    -- The owner convexity theorem rewrites the epigraph exactly in the required shape.
    simpa [S] using hφ.convex_epigraph
  have hgraph_not_mem : ((0 : P), φ 0) ∉ interior S := by
    intro hmem
    rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hmem) with ⟨ε, hε, hball⟩
    have hfst :
        (0 : P) ∈ Metric.ball (0 : P) ε := by
      simpa [Metric.mem_ball] using hε
    have hsnd :
        φ 0 - ε / 2 ∈ Metric.ball (φ 0) ε := by
      have hhalf : ε / 2 < ε := by linarith
      have habs : |(φ 0 - ε / 2) - φ 0| = ε / 2 := by
        have hcalc : (φ 0 - ε / 2) - φ 0 = -(ε / 2) := by ring
        rw [hcalc, abs_neg, abs_of_nonneg (by positivity)]
      have hhalf' : |ε| / 2 < ε := by
        simpa [abs_of_pos hε] using hhalf
      simpa [Metric.mem_ball, Real.dist_eq, habs] using hhalf'
    have hdown_prod :
        ((0 : P), φ 0 - ε / 2) ∈ Metric.ball (0 : P) ε ×ˢ Metric.ball (φ 0) ε := by
      exact ⟨hfst, hsnd⟩
    have hdown_ball :
        ((0 : P), φ 0 - ε / 2) ∈ Metric.ball ((0 : P), φ 0) ε := by
      simpa [ball_prod_same] using hdown_prod
    have hdown_mem : ((0 : P), φ 0 - ε / 2) ∈ S := hball hdown_ball
    have : φ 0 ≤ φ 0 - ε / 2 := hdown_mem.2
    linarith
  -- Theorem 3.2 supplies a nonzero supporting functional at the boundary point.
  rcases supporting_hyperplane_of_not_mem_interior hS_nonempty hS_convex hgraph_not_mem with
    ⟨L, hLne, hLsup⟩
  exact ⟨L, hLne, fun p hpdom hpφ ↦ hLsup p ⟨hpdom, hpφ⟩⟩

/-- A nonzero continuous linear functional supporting an epigraph from above at the graph
point at zero has strictly negative vertical coefficient if zero is interior to the domain. -/
lemma verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} {L : StrongDual ℝ (P × ℝ)}
    (hzero_int : (0 : P) ∈ interior domP) (hLne : L ≠ 0)
    (hLsup : ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0)) :
    L (0, (1 : ℝ)) < 0 := by
  let a : ℝ := L (0, (1 : ℝ))
  have hzero_dom : (0 : P) ∈ domP := interior_subset hzero_int
  have ha_nonpos : a ≤ 0 := by
    -- Moving vertically upward stays in the epigraph, so the support cannot increase.
    have hstep := hLsup (0, φ 0 + 1) hzero_dom (by linarith)
    have hleft : L (0, φ 0 + 1) = L (0, φ 0) + a := by
      calc
        L (0, φ 0 + 1) = L ((0, φ 0) + (0, (1 : ℝ))) := by simp
        _ = L (0, φ 0) + L (0, (1 : ℝ)) := by rw [map_add]
        _ = L (0, φ 0) + a := by simp [a]
    have hstep' : L (0, φ 0) + a ≤ L (0, φ 0) := by
      rw [← hleft]
      exact hstep
    linarith
  by_contra ha_neg
  have ha_zero : a = 0 := le_antisymm ha_nonpos (le_of_not_gt ha_neg)
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzero_int) with ⟨ε, hε, hball⟩
  have hdecomp : ∀ v : P, ∀ s : ℝ, L (v, s) = L (v, 0) + s * a := by
    intro v s
    calc
      L (v, s) = L ((v, 0) + (0, s)) := by simp
      _ = L (v, 0) + L (0, s) := by rw [map_add]
      _ = L (v, 0) + s * a := by
        rw [show ((0 : P), s) = s • ((0 : P), (1 : ℝ)) by simp, map_smul]
        simp [a]
  have hhorizontal_zero : ∀ v : P, L (v, (0 : ℝ)) = 0 := by
    intro v
    let t : ℝ := min 1 (ε / (‖v‖ + 1))
    have ht_pos : 0 < t := by
      dsimp [t]
      refine lt_min zero_lt_one ?_
      positivity
    have ht_nonneg : 0 ≤ t := ht_pos.le
    have hle : t ≤ ε / (‖v‖ + 1) := by
      dsimp [t]
      exact min_le_right _ _
    have hscaled : t * (‖v‖ + 1) ≤ ε := by
      have hden : 0 < ‖v‖ + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle hden.le
      calc
        t * (‖v‖ + 1) ≤ (ε / (‖v‖ + 1)) * (‖v‖ + 1) := hmul
        _ = ε := by field_simp [hden.ne']
    have hnorm_lt : ‖t • v‖ < ε := by
      have hlt_aux : t * ‖v‖ < t * (‖v‖ + 1) := by
        nlinarith [ht_pos]
      have htv : t * ‖v‖ < ε := lt_of_lt_of_le hlt_aux hscaled
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg] using htv
    have hball_pos : t • v ∈ Metric.ball (0 : P) ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt
    have hball_neg : (-t) • v ∈ Metric.ball (0 : P) ε := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hnorm_lt
    have hpos_mem : t • v ∈ domP := hball hball_pos
    have hneg_mem : (-t) • v ∈ domP := hball hball_neg
    have hpos_le := hLsup (t • v, φ (t • v)) hpos_mem le_rfl
    have hneg_le := hLsup ((-t) • v, φ ((-t) • v)) hneg_mem le_rfl
    have hpos_zero : t * L (v, (0 : ℝ)) ≤ 0 := by
      have : L (t • v, 0) + a * φ (t • v) ≤ a * φ 0 := by
        have htmp := hpos_le
        rw [hdecomp (t • v) (φ (t • v)), hdecomp 0 (φ 0)] at htmp
        have hzero_eval : L ((0 : P), (0 : ℝ)) = 0 := by
          change L (0 : P × ℝ) = 0
          exact map_zero L
        rw [hzero_eval] at htmp
        simpa [mul_comm, add_comm, add_left_comm, add_assoc, a] using htmp
      rw [ha_zero] at this
      have hraw : L (t • v, 0) ≤ 0 := by simpa using this
      have hmap : L (t • v, 0) = t * L (v, 0) := by
        calc
          L (t • v, 0) = L (t • (v, (0 : ℝ))) := by simp
          _ = t • L (v, (0 : ℝ)) := by rw [map_smul]
          _ = t * L (v, (0 : ℝ)) := by simp [smul_eq_mul]
      rw [hmap] at hraw
      exact hraw
    have hneg_zero : (-t) * L (v, (0 : ℝ)) ≤ 0 := by
      have : L ((-t) • v, 0) + a * φ ((-t) • v) ≤ a * φ 0 := by
        have htmp := hneg_le
        rw [hdecomp ((-t) • v) (φ ((-t) • v)), hdecomp 0 (φ 0)] at htmp
        have hzero_eval : L ((0 : P), (0 : ℝ)) = 0 := by
          change L (0 : P × ℝ) = 0
          exact map_zero L
        rw [hzero_eval] at htmp
        simpa [mul_comm, add_comm, add_left_comm, add_assoc, a] using htmp
      rw [ha_zero] at this
      have hraw : L ((-t) • v, 0) ≤ 0 := by simpa using this
      have hmap : L ((-t) • v, 0) = (-t) * L (v, 0) := by
        calc
          L ((-t) • v, 0) = L ((-t) • (v, (0 : ℝ))) := by simp
          _ = (-t) • L (v, (0 : ℝ)) := by rw [map_smul]
          _ = (-t) * L (v, (0 : ℝ)) := by simp [smul_eq_mul]
      rw [hmap] at hraw
      exact hraw
    have hnonneg : 0 ≤ t * L (v, (0 : ℝ)) := by
      linarith
    have hmul_zero : t * L (v, (0 : ℝ)) = 0 := le_antisymm hpos_zero hnonneg
    exact (mul_eq_zero.mp hmul_zero).resolve_left ht_pos.ne'
  have hLzero : L = 0 := by
    -- Vanishing on every horizontal slice together with zero vertical coefficient forces `L = 0`.
    apply ContinuousLinearMap.ext
    intro q
    rcases q with ⟨v, s⟩
    calc
      L (v, s) = L (v, (0 : ℝ)) + s * a := hdecomp v s
      _ = 0 := by simp [hhorizontal_zero v, ha_zero]
  exact hLne hLzero

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a nontrivial proper real inner-product space, disjoint closed convex sets `Q₁` and `Q₂`
are strongly separable if either set is both nonempty and bounded. The separating oriented
affine hyperplane has a nonzero normal and places `Q₁` in its open lower half-space and `Q₂`
in its open upper half-space. -/
theorem AreStronglySeparable.of_disjoint_of_bounded_one_side
    [ProperSpace E] [hE : Nontrivial E]
    (Q₁ Q₂ : Set E)
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₂_convex : Convex ℝ Q₂)
    (hdisj : Disjoint Q₁ Q₂)
    (hbounded : (Q₁.Nonempty ∧ Bornology.IsBounded Q₁) ∨
      (Q₂.Nonempty ∧ Bornology.IsBounded Q₂)) :
    AreStronglySeparable Q₁ Q₂ := by
  -- With an empty opposite side, put the offset strictly beyond the bounded functional image.
  -- Otherwise apply compact/closed Hahn–Banach separation and use the midpoint of its two
  -- levels, with the separating functional represented by its Riesz normal vector.
  rw [areStronglySeparable_iff]
  rcases hbounded with ⟨hQ₁_nonempty, hQ₁_bounded⟩ | ⟨hQ₂_nonempty, hQ₂_bounded⟩
  · have hcompact := Metric.isCompact_of_isClosed_isBounded hQ₁_closed hQ₁_bounded
    rcases Set.eq_empty_or_nonempty Q₂ with rfl | hQ₂_nonempty
    · obtain ⟨g, hg⟩ := exists_ne (0 : E)
      let f : StrongDual ℝ E := (InnerProductSpace.toDual ℝ E) g
      rcases (hcompact.image f.continuous).isBounded.bddAbove with ⟨M, hM⟩
      refine ⟨g, hg, M + 1, ?_⟩
      constructor
      · intro x hx
        have hfxle : f x ≤ M := hM ⟨x, hx, rfl⟩
        change f x < M + 1
        exact hfxle.trans_lt (by linarith)
      · intro y hy
        simp at hy
    · obtain ⟨f, u, v, hQ₁_lt, huv, hQ₂_lt⟩ :=
        geometric_hahn_banach_compact_closed hQ₁_convex
          hcompact
          hQ₂_convex hQ₂_closed hdisj
      let g : E := (InnerProductSpace.toDual ℝ E).symm f
      refine ⟨g, ?_, (u + v) / 2, ?_⟩
      · intro hg
        have hf : f = 0 := by
          calc
            f = (InnerProductSpace.toDual ℝ E) g := by simp [g]
            _ = 0 := by simp [hg]
        rcases hQ₁_nonempty with ⟨x, hx⟩
        rcases hQ₂_nonempty with ⟨y, hy⟩
        have hxlt : 0 < u := by simpa [hf] using hQ₁_lt x hx
        have hygt : v < 0 := by simpa [hf] using hQ₂_lt y hy
        linarith
      · constructor
        · intro x hx
          have hxltu : f x < u := hQ₁_lt x hx
          have hu_mid : u < (u + v) / 2 := by linarith
          change inner ℝ g x < (u + v) / 2
          simpa only [g, InnerProductSpace.toDual_symm_apply] using hxltu.trans hu_mid
        · intro y hy
          have hvlty : v < f y := hQ₂_lt y hy
          have hmid_v : (u + v) / 2 < v := by linarith
          change (u + v) / 2 < inner ℝ g y
          simpa only [g, InnerProductSpace.toDual_symm_apply] using hmid_v.trans hvlty
  · have hcompact := Metric.isCompact_of_isClosed_isBounded hQ₂_closed hQ₂_bounded
    rcases Set.eq_empty_or_nonempty Q₁ with rfl | hQ₁_nonempty
    · obtain ⟨g, hg⟩ := exists_ne (0 : E)
      let f : StrongDual ℝ E := (InnerProductSpace.toDual ℝ E) g
      rcases (hcompact.image f.continuous).isBounded.bddBelow with ⟨m, hm⟩
      refine ⟨g, hg, m - 1, ?_⟩
      constructor
      · intro x hx
        simp at hx
      · intro y hy
        have hmle : m ≤ f y := hm ⟨y, hy, rfl⟩
        change m - 1 < f y
        exact lt_of_lt_of_le (by linarith : m - 1 < m) hmle
    · obtain ⟨f, u, v, hQ₁_lt, huv, hQ₂_lt⟩ :=
        geometric_hahn_banach_closed_compact hQ₁_convex hQ₁_closed
          hQ₂_convex hcompact hdisj
      let g : E := (InnerProductSpace.toDual ℝ E).symm f
      refine ⟨g, ?_, (u + v) / 2, ?_⟩
      · intro hg
        have hf : f = 0 := by
          calc
            f = (InnerProductSpace.toDual ℝ E) g := by simp [g]
            _ = 0 := by simp [hg]
        rcases hQ₁_nonempty with ⟨x, hx⟩
        rcases hQ₂_nonempty with ⟨y, hy⟩
        have hxlt : 0 < u := by simpa [hf] using hQ₁_lt x hx
        have hygt : v < 0 := by simpa [hf] using hQ₂_lt y hy
        linarith
      · constructor
        · intro x hx
          have hxltu : f x < u := hQ₁_lt x hx
          have hu_mid : u < (u + v) / 2 := by linarith
          change inner ℝ g x < (u + v) / 2
          simpa only [g, InnerProductSpace.toDual_symm_apply] using hxltu.trans hu_mid
        · intro y hy
          have hvlty : v < f y := hQ₂_lt y hy
          have hmid_v : (u + v) / 2 < v := by linarith
          change (u + v) / 2 < inner ℝ g y
          simpa only [g, InnerProductSpace.toDual_symm_apply] using hmid_v.trans hvlty

end

/-- If `Q₁` and `Q₂` are nonempty disjoint closed convex sets in Euclidean space and at least one
is bounded, there exist a nonzero normal `g` and a common offset `γ` such that the inner product
with `g` is strictly below `γ` on `Q₂` and strictly above `γ` on `Q₁`. -/
theorem EuclideanSpace.exists_strict_separator_of_one_bounded {n : ℕ}
    (Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))) (hQ₁_nonempty : Q₁.Nonempty) (hQ₂_nonempty : Q₂.Nonempty)
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₂_convex : Convex ℝ Q₂)
    (hdisj : Disjoint Q₁ Q₂)
    (hbounded : Bornology.IsBounded Q₁ ∨ Bornology.IsBounded Q₂) :
    ∃ (g : EuclideanSpace ℝ (Fin n)) (_ : g ≠ 0) (γ : ℝ),
      (∀ x ∈ Q₂, inner ℝ g x < γ) ∧
      ∀ y ∈ Q₁, γ < inner ℝ g y := by
  have hE_nontrivial : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE_sub | hE_nontrivial
    · rcases hQ₁_nonempty with ⟨x, hx⟩
      rcases hQ₂_nonempty with ⟨y, hy⟩
      have hxy : x = y := hE_sub.elim _ _
      exact False.elim ((Set.disjoint_left.mp hdisj hx) (hxy ▸ hy))
    · exact hE_nontrivial
  have hstrong : AreStronglySeparable Q₂ Q₁ := by
    refine AreStronglySeparable.of_disjoint_of_bounded_one_side (hE := hE_nontrivial)
      Q₂ Q₁ hQ₂_closed hQ₁_closed hQ₂_convex hQ₁_convex hdisj.symm ?_
    rcases hbounded with hQ₁_bounded | hQ₂_bounded
    · right
      exact ⟨hQ₁_nonempty, hQ₁_bounded⟩
    · left
      exact ⟨hQ₂_nonempty, hQ₂_bounded⟩
  rcases areStronglySeparable_iff.mp hstrong with ⟨g, hg, γ, hsep⟩
  exact ⟨g, hg, γ, fun x hx ↦ by simpa using hsep.1 x hx, fun y hy ↦ by simpa using hsep.2 y hy⟩

namespace Convex

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed convex set `S` in a complete real inner-product space and a point `y` outside it
are strictly separated by an inner-product hyperplane. The normal is obtained by
Fréchet–Riesz representation of a Hahn–Banach separator. -/
theorem exists_inner_strict_separation [CompleteSpace E]
    (S : Set E) (hS_closed : IsClosed S) (hS_convex : Convex ℝ S) (y : E) (hy : y ∉ S) :
    ∃ p : E, ∃ α : ℝ, (∀ x ∈ S, inner ℝ p x < α) ∧ α < inner ℝ p y := by
  obtain ⟨f, α, hSlt, hylt⟩ := geometric_hahn_banach_closed_point hS_convex hS_closed hy
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, α, ?_, ?_⟩
  · intro x hx
    simpa [InnerProductSpace.toDual_symm_apply] using hSlt x hx
  · simpa [InnerProductSpace.toDual_symm_apply] using hylt

/-- Any vector whose inner-product values strictly separate a nonempty set from a point
is nonzero. -/
private lemma ne_zero_of_inner_strict_separation
    (S : Set E) (hS_nonempty : S.Nonempty) {p y : E} {α : ℝ}
    (hSlt : ∀ x ∈ S, inner ℝ p x < α) (hylt : α < inner ℝ p y) :
    p ≠ 0 := by
  intro hp
  obtain ⟨x, hx⟩ := hS_nonempty
  have hzero_lt : (0 : ℝ) < α := by
    simpa [hp] using hSlt x hx
  have hlt_zero : α < (0 : ℝ) := by
    simpa [hp] using hylt
  exact (lt_irrefl (0 : ℝ)) (hzero_lt.trans hlt_zero)

/-- An upper bound on the inner products with a fixed vector over a nonempty set also bounds
the real supremum of those inner products. -/
private lemma sSup_inner_image_le_of_bound
    (S : Set E) (hS_nonempty : S.Nonempty) {p : E} {α : ℝ}
    (hbound : ∀ x ∈ S, inner ℝ p x ≤ α) :
    sSup ((fun x : E ↦ inner ℝ p x) '' S) ≤ α := by
  exact csSup_le (hS_nonempty.image _) fun z hz ↦ by
    rcases hz with ⟨x, hx, rfl⟩
    exact hbound x hx

variable [CompleteSpace E]

/-- For a nonempty closed convex set `S` in a complete real inner-product space, every point
`y` outside `S` admits a nonzero separating normal `p` and a real threshold `α` with
`inner ℝ p x ≤ α` on `S` and `α < inner ℝ p y`. -/
theorem exists_nonzero_separating_inner
    (S : Set E) (hS_nonempty : S.Nonempty) (hS_closed : IsClosed S)
    (hS_convex : Convex ℝ S) (y : E) (hy : y ∉ S) :
    ∃ p : E, p ≠ 0 ∧ ∃ α : ℝ, α < inner ℝ p y ∧ ∀ x ∈ S, inner ℝ p x ≤ α := by
  obtain ⟨p, α, hSlt, hylt⟩ := exists_inner_strict_separation S hS_closed hS_convex y hy
  have hp_ne : p ≠ 0 := ne_zero_of_inner_strict_separation S hS_nonempty hSlt hylt
  exact ⟨p, hp_ne, α, hylt, fun x hx ↦ (hSlt x hx).le⟩

/-- For a nonempty closed convex set `S` in a complete real inner-product space and a point
`y` outside it, some nonzero normal `p` has bounded inner-product values on `S` from above,
and its value at `y` strictly exceeds their real supremum. -/
theorem exists_nonzero_separating_inner_gt_sSup
    (S : Set E) (hS_nonempty : S.Nonempty) (hS_closed : IsClosed S)
    (hS_convex : Convex ℝ S) (y : E) (hy : y ∉ S) :
    ∃ p : E, p ≠ 0 ∧
      BddAbove ((fun x : E ↦ inner ℝ p x) '' S) ∧
        inner ℝ p y > sSup ((fun x : E ↦ inner ℝ p x) '' S) := by
  obtain ⟨p, hp_ne, α, hylt, hbound⟩ :=
    exists_nonzero_separating_inner S hS_nonempty hS_closed hS_convex y hy
  have hbdd : BddAbove ((fun x : E ↦ inner ℝ p x) '' S) := by
    refine ⟨α, ?_⟩
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hbound x hx
  have hsSup_le : sSup ((fun x : E ↦ inner ℝ p x) '' S) ≤ α :=
    sSup_inner_image_le_of_bound S hS_nonempty hbound
  exact ⟨p, hp_ne, hbdd, hsSup_le.trans_lt hylt⟩

end

end Convex

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point outside a closed convex set in a finite-dimensional real inner product space
admits a strictly separating inner-product direction. -/
lemma existsStrictSeparatingInner
    (C : Set E) {y : E} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ u : E, ∃ α : ℝ, (∀ c ∈ C, inner ℝ c u < α) ∧ α < inner ℝ y u := by
  obtain ⟨p, α, hpC, hpy⟩ := Convex.exists_inner_strict_separation C hC_closed hC_convex y hy
  refine ⟨p, α, ?_, ?_⟩
  · intro c hc
    rw [real_inner_comm p c]
    exact hpC c hc
  · rw [real_inner_comm p y]
    exact hpy

end

namespace Convex

open scoped InnerProductSpace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- A point outside a closed convex set in a real Hilbert space is excluded by a closed
inner-product halfspace that contains the set. -/
theorem exists_closedHalfspace_separating
    {C : Set 𝓗} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {x : 𝓗} (hx : x ∉ C) :
    ∃ u : 𝓗, ∃ η : ℝ,
      C ⊆ {y : 𝓗 | ⟪y, u⟫_ℝ ≤ η} ∧ x ∉ {y : 𝓗 | ⟪y, u⟫_ℝ ≤ η} := by
  -- Hahn–Banach gives a strictly separating functional, and Riesz represents it by a normal.
  obtain ⟨f, η, hC_lt, hx_lt⟩ := geometric_hahn_banach_closed_point hC_convex hC_closed hx
  let u : 𝓗 := (InnerProductSpace.toDual ℝ 𝓗).symm f
  have hinner (y : 𝓗) : ⟪y, u⟫_ℝ = f y := by
    rw [real_inner_comm u y]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := 𝓗) (x := y) (y := f)
  refine ⟨u, η, ?_, ?_⟩
  · intro y hy
    change ⟪y, u⟫_ℝ ≤ η
    rw [hinner]
    exact (hC_lt y hy).le
  · change ¬ ⟪x, u⟫_ℝ ≤ η
    rw [hinner]
    exact hx_lt.not_ge

/-- A closed convex set in a real Hilbert space is the intersection of all closed
inner-product halfspaces containing it. -/
theorem eq_iInter_closedHalfspaces {C : Set 𝓗} (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) :
    C = ⋂ (u : 𝓗) (η : ℝ) (_ : C ⊆ {x : 𝓗 | ⟪x, u⟫_ℝ ≤ η}),
      {x : 𝓗 | ⟪x, u⟫_ℝ ≤ η} := by
  let halfspaces (f : StrongDual ℝ 𝓗) : Set 𝓗 :=
    ⋂ (η : ℝ) (_ : ∀ y ∈ C, RCLike.re (f y) ≤ η), {x | RCLike.re (f x) ≤ η}
  have hC : C = ⋂ f, halfspaces f :=
    (RCLike.iInter_halfSpaces_eq' (𝕜 := ℝ) hC_convex hC_closed).symm
  -- Reindex by Riesz normals. Evaluation identifies both the halfspaces and their containment.
  have hreindex := (InnerProductSpace.toDual ℝ 𝓗).surjective.iInter_comp halfspaces
  have hinner (u y : 𝓗) : RCLike.re (InnerProductSpace.toDual ℝ 𝓗 u y) = ⟪y, u⟫_ℝ := by
    change InnerProductSpace.toDual ℝ 𝓗 u y = ⟪y, u⟫_ℝ
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm y u]
  simpa only [halfspaces, hinner, Set.subset_def, Set.mem_ofPred_eq] using hC.trans hreindex.symm

end Convex

section

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A nonempty convex set has nonempty interior when regarded as a subset of its affine span. -/
private lemma exists_carrierInteriorPoint_of_nonemptyConvex {G : Set F}
    (hG : Convex ℝ G) (hGne : G.Nonempty) :
    ∃ y : _root_.affineSpan ℝ G, y ∈ interior (((↑) : _root_.affineSpan ℝ G → F) ⁻¹' G) := by
  -- intrinsic interior is defined as ordinary interior in the affine-span carrier.
  obtain ⟨x, hx⟩ := hGne.intrinsicInterior hG
  rcases mem_intrinsicInterior.mp hx with ⟨y, hy, rfl⟩
  exact ⟨y, hy⟩

/-- For a convex set `G` in a finite-dimensional real normed space and a point `m` in its
intrinsic frontier, there is an ambient affine functional with `a m ≤ a x` on `G` and
strict inequality at some point of `G`. -/
theorem Convex.exists_affineSeparator_of_mem_intrinsicFrontier {G : Set F} {m : F}
    (hG : Convex ℝ G) (hm : m ∈ intrinsicFrontier ℝ G) :
    ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ G, a m ≤ a x) ∧ ∃ y ∈ G, a m < a y := by
  let Carrier : Set (_root_.affineSpan ℝ G) := ((↑) ⁻¹' G : Set (_root_.affineSpan ℝ G))
  obtain ⟨mₛ, hmₛ, hm_coe⟩ :
      ∃ y : _root_.affineSpan ℝ G, y ∈ frontier Carrier ∧ (y : F) = m := by
    simpa [Carrier] using hm
  have hGne : G.Nonempty := by
    -- an intrinsic-frontier point belongs to the intrinsic closure, so the carrier
    -- cannot be empty.
    have hclosure : m ∈ intrinsicClosure ℝ G :=
      intrinsicFrontier_subset_intrinsicClosure hm
    exact (show (intrinsicClosure ℝ G).Nonempty from ⟨m, hclosure⟩).ofIntrinsicClosure
  obtain ⟨uₛ, huₛ⟩ := exists_carrierInteriorPoint_of_nonemptyConvex hG hGne
  -- Local instance justification (proof-local temporary data): the transported point mₛ supplies the affine span torsor nonemptiness needed by constVSub.
  letI : Nonempty (_root_.affineSpan ℝ G) := ⟨mₛ⟩
  let e := AffineIsometryEquiv.constVSub ℝ mₛ
  let γ : (_root_.affineSpan ℝ G).direction →ᵃ[ℝ] F :=
    (_root_.affineSpan ℝ G).subtype.comp e.symm.toAffineEquiv.toAffineMap
  let H : Set (_root_.affineSpan ℝ G).direction := γ ⁻¹' G
  have hH : H = e '' Carrier := by
    ext v
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa [H, Carrier, γ]
    · rintro ⟨x, hx, rfl⟩
      simpa [H, Carrier, γ]
  have hH_conv : Convex ℝ H := by
    -- after translating the affine-span carrier so that `m` becomes `0`, the
    -- carrier becomes an ordinary convex set in the direction space.
    simpa [H, γ] using hG.affine_preimage γ
  have hzero_frontier : (0 : (_root_.affineSpan ℝ G).direction) ∈ frontier H := by
    rw [hH]
    have hm_img : e mₛ ∈ e '' frontier Carrier := ⟨mₛ, hmₛ, rfl⟩
    have hm_front : e mₛ ∈ frontier (e '' Carrier) := by
      exact (e.toHomeomorph.image_frontier Carrier) ▸ hm_img
    simpa [e] using hm_front
  have hzero_not_mem_interior : (0 : (_root_.affineSpan ℝ G).direction) ∉ interior H := by
    exact fun hzero_int ↦ hzero_frontier.2 hzero_int
  have hH_int : (interior H).Nonempty := by
    rw [hH]
    have hu_img : e uₛ ∈ e '' interior Carrier := ⟨uₛ, huₛ, rfl⟩
    have hu_int : e uₛ ∈ interior (e '' Carrier) := by
      exact (e.toHomeomorph.image_interior Carrier) ▸ hu_img
    exact ⟨e uₛ, hu_int⟩
  obtain ⟨f, hf_ne, hf_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hH_conv hzero_not_mem_interior hH_int
  have hCarrier_top : affineSpan ℝ Carrier = ⊤ := by
    exact @affineSpan_coe_preimage_eq_top ℝ F F _ _ _ _ G hGne.to_subtype
  have hH_top : affineSpan ℝ H = ⊤ := by
    rw [hH]
    exact AffineMap.span_eq_top_of_surjective
      (f := e.toAffineEquiv.toAffineMap) e.toAffineEquiv.surjective hCarrier_top
  have hstrict_on_H : ∃ z ∈ H, f z < 0 := by
    by_contra hno
    have hEqZero : Set.EqOn f.toAffineMap (AffineMap.const ℝ _ (0 : ℝ)) H := by
      intro z hz
      have hz_nonneg : 0 ≤ f z := by
        exact not_lt.mp (fun hzlt ↦ hno ⟨z, hz, hzlt⟩)
      have hz_nonpos : f z ≤ 0 := by
        simpa using hf_le z hz
      have hz_zero : f z = 0 := le_antisymm hz_nonpos hz_nonneg
      simpa using hz_zero
    have hf_zero_aff : f.toAffineMap = AffineMap.const ℝ _ (0 : ℝ) :=
      AffineMap.ext_on hH_top hEqZero
    have hf_zero : f = 0 := by
      ext z
      have hz := congrArg (fun g : (_root_.affineSpan ℝ G).direction →ᵃ[ℝ] ℝ ↦ g z) hf_zero_aff
      simpa using hz
    exact hf_ne hf_zero
  obtain ⟨z, hzH, hzlt⟩ := hstrict_on_H
  let c : (_root_.affineSpan ℝ G) →ᵃ[ℝ] ℝ :=
    ((-f).toAffineMap).comp e.toAffineEquiv.toAffineMap
  obtain ⟨a, ha_ext⟩ := AffineSubspace.exists_affineMap_extension (_root_.affineSpan ℝ G) c
  have ha_ge : ∀ x ∈ G, a m ≤ a x := by
    intro x hx
    let xₛ : _root_.affineSpan ℝ G := ⟨x, subset_affineSpan ℝ G hx⟩
    have hxH : e xₛ ∈ H := by
      simpa [H, Carrier, γ] using hx
    have hx_nonpos : f (e xₛ) ≤ 0 := by
      simpa using hf_le (e xₛ) hxH
    -- the separator is normalized so that `a m = 0`, hence `a` is nonnegative on
    -- all of `G`.
    calc
      a m = c mₛ := by simpa [hm_coe] using ha_ext mₛ
      _ = 0 := by simp [c, e]
      _ ≤ c xₛ := by
        change 0 ≤ -f (e xₛ)
        linarith
      _ = a x := by simpa [xₛ] using (ha_ext xₛ).symm
  have ha_strict : ∃ y ∈ G, a m < a y := by
    rw [hH] at hzH
    rcases hzH with ⟨yₛ, hyₛ, rfl⟩
    refine ⟨(yₛ : F), ?_, ?_⟩
    · simpa [Carrier] using hyₛ
    · -- the nonzero separator is not constant on the carrier, giving a strict
      -- supporting witness after extending back to the ambient space.
      calc
        a m = c mₛ := by simpa [hm_coe] using ha_ext mₛ
        _ = 0 := by simp [c, e]
        _ < c yₛ := by
          change 0 < -f (e yₛ)
          linarith
        _ = a yₛ := by simpa using (ha_ext yₛ).symm
  exact ⟨a, ha_ge, ha_strict⟩

end

section

open scoped InnerProductSpace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The support-function inequality is equivalent to the corresponding pointwise
inner-product inequalities. -/
theorem innerSupremumOn_le_innerInfimumOn_iff_forall_inner_le (C D : Set 𝓗) (u : 𝓗) :
    SupportFunction.support_function_primal C u ≤ innerInfimumOn D u ↔
      ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
  rw [SupportFunction.support_function_primal_apply_eq_sSup, innerInfimumOn_eq_sInf_image]
  constructor
  · intro hsep x hx y hy
    have hx_le : (⟪x, u⟫_ℝ : EReal) ≤
        sSup ((fun z : 𝓗 ↦ (⟪z, u⟫_ℝ : EReal)) '' C) :=
      le_sSup ⟨x, hx, rfl⟩
    have hy_ge : sInf ((fun z : 𝓗 ↦ (⟪z, u⟫_ℝ : EReal)) '' D) ≤
        (⟪y, u⟫_ℝ : EReal) :=
      sInf_le ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((hx_le.trans hsep).trans hy_ge)
  · intro hxy
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hxy x hx y hy)

/-- Two subsets `C` and `D` of a real inner-product space are separated when some nonzero
vector `u` has extended-real inner-product supremum on `C` at most its infimum on `D`. -/
def AreSeparated (C D : Set 𝓗) : Prop :=
  ∃ u : 𝓗, u ≠ 0 ∧ SupportFunction.support_function_primal C u ≤ innerInfimumOn D u

/-- Two sets are separated exactly when there is a nonzero normal vector whose inner-product
supremum on the first set does not exceed the inner-product infimum on the second. -/
@[simp] theorem areSeparated_iff_exists_nonzero (C D : Set 𝓗) :
    AreSeparated C D ↔
      ∃ u : 𝓗, u ≠ 0 ∧ SupportFunction.support_function_primal C u ≤ innerInfimumOn D u := Iff.rfl

/-- Two sets are separated exactly when there is a nonzero normal vector whose inner products on
the first set are pointwise bounded above by those on the second set. -/
theorem areSeparated_iff_exists_nonzero_forall_inner_le (C D : Set 𝓗) :
    AreSeparated C D ↔
      ∃ u : 𝓗, u ≠ 0 ∧ ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
  rw [areSeparated_iff_exists_nonzero]
  constructor
  · rintro ⟨u, hu, hsep⟩
    exact ⟨u, hu, (innerSupremumOn_le_innerInfimumOn_iff_forall_inner_le C D u).mp hsep⟩
  · rintro ⟨u, hu, hxy⟩
    exact ⟨u, hu, (innerSupremumOn_le_innerInfimumOn_iff_forall_inner_le C D u).mpr hxy⟩

/-- A nonzero vector whose inner products on `C` are pointwise bounded above by those on `D`
separates `C` and `D`. -/
theorem areSeparated_of_forall_inner_le {C D : Set 𝓗} {u : 𝓗} (hu : u ≠ 0)
    (hxy : ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ) :
    AreSeparated C D :=
  (areSeparated_iff_exists_nonzero_forall_inner_le C D).2 ⟨u, hu, hxy⟩

/-- A separating support-function inequality yields the corresponding pointwise
inner-product inequalities. -/
theorem forall_inner_le_of_innerSupremumOn_le_innerInfimumOn {C D : Set 𝓗} {u : 𝓗}
    (hsep : SupportFunction.support_function_primal C u ≤ innerInfimumOn D u) :
    ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ :=
  (innerSupremumOn_le_innerInfimumOn_iff_forall_inner_le C D u).1 hsep

section

open Filter

/-- Two nonempty sets with a pointwise strict separator also have a unit normal preserving
the strict inequalities. -/
private lemma unit_separator_of_pointwise_strict {C D : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hpoint : ∃ u : 𝓗, ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ < ⟪y, u⟫_ℝ) :
    ∃ v : 𝓗, ‖v‖ = 1 ∧ ∀ x ∈ C, ∀ y ∈ D, ⟪x, v⟫_ℝ < ⟪y, v⟫_ℝ := by
  -- Extract a pointwise strict separator and show it is nonzero by evaluating it on one pair of points.
  rcases hpoint with ⟨u, hu_point⟩
  obtain ⟨x0, hx0⟩ := hC_nonempty
  obtain ⟨y0, hy0⟩ := hD_nonempty
  have hu_ne : u ≠ 0 := by
    intro hu0
    have : (0 : ℝ) < 0 := by
      simpa [hu0] using hu_point x0 hx0 y0 hy0
    exact lt_irrefl _ this
  -- Rescale the normal vector to norm one; positivity of the scale preserves the strict inequalities.
  let v : 𝓗 := ‖u‖⁻¹ • u
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_norm : ‖v‖ = 1 := by
    change ‖(‖u‖⁻¹ : ℝ) • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  refine ⟨v, hv_norm, ?_⟩
  intro x hx y hy
  have hu_lt : ⟪x, u⟫_ℝ < ⟪y, u⟫_ℝ := hu_point x hx y hy
  simp only [v, real_inner_smul_right]
  exact mul_lt_mul_of_pos_left hu_lt (inv_pos.mpr hnorm_pos)

/-- Eventual strict inner-product inequalities along a convergent subsequence give a weak
inequality at the limit. -/
private lemma inner_le_of_eventually_lt_along_subseq {v : ℕ → 𝓗} {φ : ℕ → ℕ} {u x y : 𝓗}
    (hvu : Tendsto (fun n ↦ v (φ n)) atTop (nhds u))
    (hevent : ∀ᶠ n in atTop, ⟪x, v (φ n)⟫_ℝ < ⟪y, v (φ n)⟫_ℝ) :
    ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
  -- Apply continuity of the inner product to both coordinate functionals.
  have hx_tendsto : Tendsto (fun n ↦ ⟪x, v (φ n)⟫_ℝ) atTop (nhds ⟪x, u⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto u).comp hvu
  have hy_tendsto : Tendsto (fun n ↦ ⟪y, v (φ n)⟫_ℝ) atTop (nhds ⟪y, u⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto u).comp hvu
  -- The order is closed, so eventual strict inequalities yield a weak inequality at the limit.
  exact le_of_tendsto_of_tendsto hx_tendsto hy_tendsto (hevent.mono fun n hn ↦ hn.le)

/-- Two nonempty disjoint closed convex sets in a finite-dimensional real inner-product space
are weakly separated by a nonzero normal, whose inner-product supremum on the first set is at
most its inner-product infimum on the second. -/
theorem areSeparated_of_disjoint_of_closed_convex [FiniteDimensional ℝ 𝓗]
    {C D : Set 𝓗} (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (hD_nonempty : D.Nonempty) (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
    (hCD : Disjoint C D) :
    AreSeparated C D := by
  classical
  obtain ⟨y0, hy0D⟩ := hD_nonempty
  let Dn : ℕ → Set 𝓗 := fun n ↦ D ∩ Metric.closedBall y0 (n : ℝ)
  -- Exhaust `D` by bounded closed convex truncations centered at a fixed point of `D`.
  have hDn_nonempty : ∀ n, (Dn n).Nonempty := by
    intro n
    refine ⟨y0, hy0D, ?_⟩
    simp [Metric.mem_closedBall]
  have hDn_closed : ∀ n, IsClosed (Dn n) := by
    intro n
    exact hD_closed.inter
      (Metric.isClosed_closedBall : IsClosed (Metric.closedBall y0 (n : ℝ)))
  have hDn_convex : ∀ n, Convex ℝ (Dn n) := by
    intro n
    exact hD_convex.inter (convex_closedBall y0 (n : ℝ))
  have hDn_compact : ∀ n, IsCompact (Dn n) := by
    intro n
    exact (isCompact_closedBall y0 (n : ℝ)).of_isClosed_subset (hDn_closed n) fun z hz ↦ hz.2
  have hDn_disjoint : ∀ n, Disjoint C (Dn n) := by
    intro n
    exact hCD.inter_right (Metric.closedBall y0 (n : ℝ))
  -- Apply mathlib's compact/closed Hahn-Banach separation theorem to each truncation, then convert
  -- the separating functional to an inner-product vector using Riesz representation.
  have hstrict : ∀ n, ∃ u : 𝓗, ∀ x ∈ C, ∀ y ∈ Dn n, ⟪x, u⟫_ℝ < ⟪y, u⟫_ℝ := by
    intro n
    obtain ⟨f, a, b, hCside, hab, hDside⟩ :=
      geometric_hahn_banach_closed_compact hC_convex hC_closed (hDn_convex n) (hDn_compact n)
        (hDn_disjoint n)
    let u : 𝓗 := (InnerProductSpace.toDual ℝ 𝓗).symm f
    refine ⟨u, ?_⟩
    intro x hx y hy
    have hxy : f x < f y := lt_trans (hCside x hx) (lt_trans hab (hDside y hy))
    rw [real_inner_comm u x, real_inner_comm u y]
    simpa only [u, InnerProductSpace.toDual_symm_apply] using hxy
  choose v hv_norm hv_lt using fun n ↦
    unit_separator_of_pointwise_strict hC_nonempty (hDn_nonempty n) (hstrict n)
  have hv_mem : ∀ n, v n ∈ Metric.closedBall (0 : 𝓗) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm n]
  -- Extract a convergent subsequence of unit normals from the bounded sequence.
  obtain ⟨u, -, φ, hφmono, hφtendsto⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hv_mem
  have hu_norm : ‖u‖ = 1 := by
    have hnorm_tendsto : Tendsto (fun n ↦ ‖v (φ n)‖) atTop (nhds ‖u‖) := hφtendsto.norm
    have hconst : Tendsto (fun n ↦ ‖v (φ n)‖) atTop (nhds 1) := by
      exact tendsto_const_nhds.congr fun n ↦ (hv_norm (φ n)).symm
    exact tendsto_nhds_unique hnorm_tendsto hconst
  have hu_ne : u ≠ 0 := by
    intro hu0
    simp [hu0] at hu_norm
  -- For fixed `x ∈ C` and `y ∈ D`, the truncations eventually contain `y`, so the strict
  -- subsequence inequalities pass to the limit.
  have hlimit : ∀ x ∈ C, ∀ y ∈ D, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
    intro x hx y hy
    have hy_event : ∀ᶠ n in atTop, y ∈ Dn (φ n) := by
      let N : ℕ := ⌈dist y0 y⌉₊
      filter_upwards [eventually_ge_atTop N] with n hn
      change y ∈ D ∩ Metric.closedBall y0 (φ n : ℝ)
      refine ⟨hy, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      calc
        dist y0 y ≤ N := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast hn
        _ ≤ φ n := by exact_mod_cast (hφmono.id_le n)
    have hstrict_event : ∀ᶠ n in atTop, ⟪x, v (φ n)⟫_ℝ < ⟪y, v (φ n)⟫_ℝ := by
      exact hy_event.mono fun n hyn ↦ hv_lt (φ n) x hx y hyn
    exact inner_le_of_eventually_lt_along_subseq hφtendsto hstrict_event
  -- Convert the pointwise inequalities for the limit vector into the definition of separation.
  exact areSeparated_of_forall_inner_le hu_ne hlimit

end

/-- Two sets are strongly separated when some nonzero vector yields a strict gap between the
corresponding inner-product supremum and infimum. -/
def AreStronglySeparated (C D : Set 𝓗) : Prop :=
  ∃ u : 𝓗, u ≠ 0 ∧ SupportFunction.support_function_primal C u < innerInfimumOn D u

/-- Two sets are strongly separated exactly when there is a nonzero normal vector whose
inner-product supremum on the first set is strictly smaller than the inner-product infimum on the
second. -/
theorem areStronglySeparated_iff_exists_nonzero (C D : Set 𝓗) :
    AreStronglySeparated C D ↔
      ∃ u : 𝓗, u ≠ 0 ∧ SupportFunction.support_function_primal C u < innerInfimumOn D u := Iff.rfl

open scoped Pointwise

/-- A strict negative upper bound on the inner product with `u` over `C - D` yields a
uniform pointwise margin between the inner-product values on `C` and `D`. -/
private lemma pointwise_margin_of_sub_upper_bound {C D : Set 𝓗} {u : 𝓗} {ε : ℝ}
    (hbound : ∀ z ∈ C - D, ⟪z, u⟫_ℝ < -ε) :
    ∀ c ∈ C, ∀ d ∈ D, (⟪c, u⟫_ℝ : EReal) + ε ≤ (⟪d, u⟫_ℝ : EReal) := by
  intro c hc d hd
  have hmem : c - d ∈ C - D := Set.mem_sub.mpr ⟨c, hc, d, hd, rfl⟩
  have hlt : ⟪c - d, u⟫_ℝ < -ε := hbound (c - d) hmem
  have hle : ⟪c, u⟫_ℝ + ε ≤ ⟪d, u⟫_ℝ := by
    rw [inner_sub_left] at hlt
    linarith
  have hcast : (((⟪c, u⟫_ℝ + ε : ℝ) : EReal) ≤ (⟪d, u⟫_ℝ : EReal)) := by
    exact_mod_cast hle
  simpa [EReal.coe_add] using hcast

/-- A uniform positive inner-product margin between two nonempty sets yields a strict gap
between the supremum on `C` and the infimum on `D`. -/
private lemma areStronglySeparated_of_uniform_inner_margin {C D : Set 𝓗} {u : 𝓗} {ε : ℝ}
    (hC : C.Nonempty) (hD : D.Nonempty) (hε : 0 < ε)
    (hmargin : ∀ c ∈ C, ∀ d ∈ D, (⟪c, u⟫_ℝ : EReal) + ε ≤ (⟪d, u⟫_ℝ : EReal)) :
    AreStronglySeparated C D := by
  have hu_ne : u ≠ 0 := by
    intro hu0
    obtain ⟨c, hc⟩ := hC
    obtain ⟨d, hd⟩ := hD
    have h : ((0 : ℝ) : EReal) + ε ≤ (0 : EReal) := by
      simpa [hu0] using hmargin c hc d hd
    have hε' : ((0 : ℝ) : EReal) < ε := by
      exact_mod_cast hε
    exact (not_le_of_gt hε') (by simpa using h)
  refine ⟨u, hu_ne, ?_⟩
  let S : Set EReal := (fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C
  let T : Set EReal := (fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' D
  have hε_ne_top : ((ε : ℝ) : EReal) ≠ ⊤ := by simp
  have hε_ne_bot : ((ε : ℝ) : EReal) ≠ ⊥ := by simp
  have hnegε_ne_top : ((-ε : ℝ) : EReal) ≠ ⊤ := by simp
  have hsup_bound : sSup S ≤ sInf T - ε := by
    refine (isLUB_sSup S).2 ?_
    rintro _ ⟨c, hc, rfl⟩
    refine (EReal.le_sub_iff_add_le (Or.inl hε_ne_bot) (Or.inl hε_ne_top)).2 ?_
    refine (isGLB_sInf T).2 ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hmargin c hc d hd
  have hsup_margin : sSup S + ε ≤ sInf T := EReal.add_le_of_le_sub hsup_bound
  obtain ⟨c0, hc0⟩ := hC
  obtain ⟨d0, hd0⟩ := hD
  have hsSup_upper : sSup S ≤ (⟪d0, u⟫_ℝ : EReal) - ε := by
    refine (isLUB_sSup S).2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (EReal.le_sub_iff_add_le (Or.inl hε_ne_bot) (Or.inl hε_ne_top)).2
      (hmargin c hc d0 hd0)
  have hinner_d0_ne_top : (⟪d0, u⟫_ℝ : EReal) ≠ ⊤ := by simp
  have hsSup_upper_ne_top : ((⟪d0, u⟫_ℝ : EReal) - ε) ≠ ⊤ := by
    have hfinite : (⟪d0, u⟫_ℝ : EReal) + (-ε : EReal) ≠ ⊤ :=
      EReal.add_ne_top hinner_d0_ne_top hnegε_ne_top
    simpa [sub_eq_add_neg] using hfinite
  have hsSup_ne_top : sSup S ≠ ⊤ :=
    ne_top_of_le_ne_top hsSup_upper_ne_top hsSup_upper
  have hsSup_ne_bot : sSup S ≠ ⊥ := by
    have : (⟪c0, u⟫_ℝ : EReal) ≤ sSup S := le_sSup ⟨c0, hc0, rfl⟩
    exact ne_bot_of_le_ne_bot (by simp) this
  have hsInf_lower : (⟪c0, u⟫_ℝ : EReal) + ε ≤ sInf T := by
    refine (isGLB_sInf T).2 ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hmargin c0 hc0 d hd
  have hsInf_ne_top : sInf T ≠ ⊤ :=
    ne_top_of_le_ne_top hinner_d0_ne_top (sInf_le ⟨d0, hd0, rfl⟩)
  have hinner_c0_margin_ne_bot : (⟪c0, u⟫_ℝ : EReal) + ε ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨by simp, hε_ne_bot⟩
  have hsInf_ne_bot : sInf T ≠ ⊥ :=
    ne_bot_of_le_ne_bot hinner_c0_margin_ne_bot hsInf_lower
  have hsSup_plus_ne_bot : sSup S + ε ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hsSup_ne_bot, hε_ne_bot⟩
  have h' : (sSup S + ε).toReal ≤ (sInf T).toReal :=
    EReal.toReal_le_toReal hsup_margin hsSup_plus_ne_bot hsInf_ne_top
  have hadd : (sSup S + ε).toReal = (sSup S).toReal + ε :=
    EReal.toReal_add hsSup_ne_top hsSup_ne_bot hε_ne_top hε_ne_bot
  have hreal : (sSup S).toReal + ε ≤ (sInf T).toReal := by
    simpa [hadd] using h'
  have hlt_real : (sSup S).toReal < (sInf T).toReal :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε) hreal
  rw [SupportFunction.support_function_primal_apply_eq_sSup, innerInfimumOn_eq_sInf_image]
  change sSup S < sInf T
  rw [← EReal.coe_toReal hsSup_ne_top hsSup_ne_bot, ← EReal.coe_toReal hsInf_ne_top hsInf_ne_bot]
  exact_mod_cast hlt_real

/-- If nonempty subsets `C` and `D` of a real Hilbert space are disjoint and their
Minkowski difference `C - D` is closed and convex, then `C` and `D` are strongly separated. -/
theorem areStronglySeparated_of_disjoint_of_closed_convex_sub [CompleteSpace 𝓗]
    {C D : Set 𝓗}
    (hC : C.Nonempty) (hD : D.Nonempty) (hCD : Disjoint C D) (hclosed : IsClosed (C - D))
    (hconvex : Convex ℝ (C - D)) : AreStronglySeparated C D := by
  obtain ⟨u, β, hsub, hβ0⟩ :=
    Convex.exists_inner_strict_separation (C - D) hclosed hconvex 0 hCD.zero_notMem_sub_set
  have hβ : β < 0 := by simpa using hβ0
  have hbound : ∀ z ∈ C - D, ⟪z, u⟫_ℝ < -(-β) := by
    intro z hz
    simpa only [neg_neg, real_inner_comm z u] using hsub z hz
  exact areStronglySeparated_of_uniform_inner_margin hC hD (neg_pos.mpr hβ)
    (pointwise_margin_of_sub_upper_bound hbound)

/-- Two nonempty closed convex disjoint subsets `C` and `D` of a real Hilbert space are
strongly separated if `D` is bounded. -/
theorem areStronglySeparated_of_disjoint_of_bounded_right [CompleteSpace 𝓗]
    {C D : Set 𝓗} (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (hD_nonempty : D.Nonempty) (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
    (hCD : Disjoint C D) (hD_bounded : Bornology.IsBounded D) : AreStronglySeparated C D := by
  refine
    areStronglySeparated_of_disjoint_of_closed_convex_sub
      hC_nonempty hD_nonempty hCD ?_ ?_
  · simpa [sub_eq_add_neg] using
      IsClosed.add_of_convex_of_isBounded hC_closed hC_convex
        hD_closed.neg hD_convex.neg hD_bounded.neg
  · simpa using hC_convex.sub hD_convex

/-- A nonempty closed convex set `C` in a real Hilbert space is strongly separated from
the singleton `{x}` whenever `x ∉ C`, with the supremum taken over `C`. -/
theorem areStronglySeparated_singleton_of_not_mem [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {x : 𝓗}
    (hx : x ∉ C) : AreStronglySeparated C ({x} : Set 𝓗) :=
  areStronglySeparated_of_disjoint_of_bounded_right hC_nonempty hC_closed hC_convex
    (Set.singleton_nonempty x) isClosed_singleton (convex_singleton x)
    (Set.disjoint_singleton_right.mpr hx) Bornology.isBounded_singleton

/-- If `x` lies outside a nonempty closed convex set `C` in a real Hilbert space, there is a
nonzero direction `u` in which the extended-real support value of `C` is strictly less than
`⟪x, u⟫_ℝ`. -/
theorem exists_nonzero_support_function_primal_lt_inner [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {x : 𝓗}
    (hx : x ∉ C) :
    ∃ u : 𝓗, u ≠ 0 ∧ SupportFunction.support_function_primal C u < (⟪x, u⟫_ℝ : EReal) := by
  have hsep := (areStronglySeparated_iff_exists_nonzero C ({x} : Set 𝓗)).mp
    (areStronglySeparated_singleton_of_not_mem hC_nonempty hC_closed hC_convex hx)
  simpa only [innerInfimumOn_singleton] using hsep

/-- The closed convex hull of a set in a real Hilbert space is the intersection of its
support halfspaces over all directions. -/
theorem Convex.closure_convexHull_eq_iInter_supportHalfspace [CompleteSpace 𝓗] (C : Set 𝓗) :
    closure (convexHull ℝ C) = ⋂ u : 𝓗, SupportFunction.supportHalfspace C u := by
  rw [← closedConvexHull_eq_closure_convexHull]
  have hsubset : C ⊆ closedConvexHull ℝ C := fun _ hx ↦ subset_closedConvexHull hx
  apply Set.Subset.antisymm
  · intro x hx
    exact Set.mem_iInter.mpr fun u ↦
      closedConvexHull_min (SupportFunction.subset_supportHalfspace C u)
        (SupportFunction.convex_supportHalfspace C u)
        (SupportFunction.isClosed_supportHalfspace C u) hx
  · intro x hx
    rcases C.eq_empty_or_nonempty with rfl | hC
    · have hzero := (SupportFunction.mem_supportHalfspace_iff (∅ : Set 𝓗) 0 x).mp
        (Set.mem_iInter.mp hx 0)
      rw [SupportFunction.support_function_primal_apply_eq_sSup, Set.image_empty, sSup_empty]
        at hzero
      exact (not_le_of_gt (EReal.bot_lt_coe _) hzero).elim
    by_contra hxHull
    obtain ⟨u, -, hu⟩ := exists_nonzero_support_function_primal_lt_inner
      (hC.mono hsubset) isClosed_closedConvexHull convex_closedConvexHull hxHull
    have hx_le := (SupportFunction.mem_supportHalfspace_iff C u x).mp (Set.mem_iInter.mp hx u)
    exact (not_lt_of_ge (hx_le.trans (SupportFunction.support_function_primal_mono hsubset u))) hu

/-- A point is separated from `D` when some nonzero normal vector bounds its evaluation by the
inner-product infimum on `D`. -/
def IsSeparatedFrom (x : 𝓗) (D : Set 𝓗) : Prop :=
  ∃ u : 𝓗, u ≠ 0 ∧ (⟪x, u⟫_ℝ : EReal) ≤ innerInfimumOn D u

/-- A point is separated from `D` exactly when its singleton is separated from `D`. -/
@[simp] theorem isSeparatedFrom_iff_singleton (x : 𝓗) (D : Set 𝓗) :
    IsSeparatedFrom x D ↔ AreSeparated ({x} : Set 𝓗) D := by
  rw [IsSeparatedFrom, areSeparated_iff_exists_nonzero]
  simp only [SupportFunction.support_function_primal_singleton]

/-- A point is strongly separated from `D` when some nonzero normal vector yields a strict gap
between its value at `x` and the inner-product infimum on `D`. -/
def IsStronglySeparatedFrom (x : 𝓗) (D : Set 𝓗) : Prop :=
  ∃ u : 𝓗, u ≠ 0 ∧ (⟪x, u⟫_ℝ : EReal) < innerInfimumOn D u

/-- A point is strongly separated from `D` exactly when its singleton is strongly separated from
`D`. -/
theorem isStronglySeparatedFrom_iff_singleton (x : 𝓗) (D : Set 𝓗) :
    IsStronglySeparatedFrom x D ↔ AreStronglySeparated ({x} : Set 𝓗) D := by
  rw [IsStronglySeparatedFrom, areStronglySeparated_iff_exists_nonzero]
  simp only [SupportFunction.support_function_primal_singleton]

end
