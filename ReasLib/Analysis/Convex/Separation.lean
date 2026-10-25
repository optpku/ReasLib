/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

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

/-- A nonempty convex set in a finite-dimensional real normed space has a nonzero continuous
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
has a nonzero continuous linear functional supporting its epigraph from above. -/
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

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point outside a closed convex set in a finite-dimensional real inner product space
has a strictly separating inner-product direction. -/
lemma existsStrictSeparatingInner
    (C : Set E) {y : E} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ u : E, ∃ α : ℝ, (∀ c ∈ C, inner ℝ c u < α) ∧ α < inner ℝ y u := by
  -- Convert Hahn-Banach's separating functional to a vector through the Riesz map.
  obtain ⟨p, α, hpC, hpy⟩ := geometric_hahn_banach_closed_point hC_convex hC_closed hy
  refine ⟨(InnerProductSpace.toDual ℝ E).symm p, α, ?_, ?_⟩
  · intro c hc
    have hc' : inner ℝ ((InnerProductSpace.toDual ℝ E).symm p) c = p c := by
      simpa using
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := c) (y := p))
    calc
      inner ℝ c ((InnerProductSpace.toDual ℝ E).symm p)
          = inner ℝ ((InnerProductSpace.toDual ℝ E).symm p) c := by
            rw [real_inner_comm]
      _ = p c := hc'
      _ < α := hpC c hc
  · have hy' : inner ℝ ((InnerProductSpace.toDual ℝ E).symm p) y = p y := by
      simpa using
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := y) (y := p))
    calc
      α < p y := hpy
      _ = inner ℝ ((InnerProductSpace.toDual ℝ E).symm p) y := by rw [← hy']
      _ = inner ℝ y ((InnerProductSpace.toDual ℝ E).symm p) := by rw [real_inner_comm]

end
