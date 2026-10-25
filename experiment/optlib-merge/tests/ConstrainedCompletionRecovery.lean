/- Source: optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3, Optimality/Constrained_Problem.lean. Original Lean contracts retained; public ray/Mathlib local inverse reused. -/
import ReasLib.Optimization.Constraints.FeasibleSet
import «experiment».«optlib-merge».tests.ConstrainedRegularMapRecovery
import «experiment».«optlib-merge».tests.ConstrainedAuxRecovery
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
noncomputable section
open Set Filter
open scoped Topology
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem InnerProductSpace Matrix
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
theorem LICQ_linearized_feasible_directions_sub_posTangentCone
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.equality_constraints i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.inequality_constraints i) x)
    (LIx : p.LICQ x) (hdomain : p.domain = univ) :
    p.linearized_feasible_directions x ⊆ legacyPosTangentConeAt p.FeasSet x := by
  classical
  intro v hv
  let gradc := fun z : EuclideanSpace ℝ (Fin n) => fun i : p.active_set x =>
    if i.1 ∈ τ then gradient (p.equality_constraints i) z else gradient (p.inequality_constraints i) z
  let A : EuclideanSpace ℝ (Fin n) → Matrix (p.active_set x) (Fin n) ℝ :=
    fun z i => (gradc z i).ofLp
  let Ax : Matrix (p.active_set x) (Fin n) ℝ := A x
  let m := (p.active_set x).card
  have hmlen : m ≤ n := LICQ_mlen x LIx rfl
  have hA : Ax = fun i : p.active_set x => if i.1 ∈ τ then
      (gradient (p.equality_constraints i) x).ofLp else
      (gradient (p.inequality_constraints i) x).ofLp := by
    funext i; by_cases hi : i.1 ∈ τ <;> simp [Ax, A, gradc, hi]
  have hArank : Ax.rank = m := by simpa [m] using LICQ_Axfullrank x LIx hA
  obtain ⟨Z, hAZ, hZrank⟩ := LICQ_existZ x LIx (m := m) rfl hA
  let Jz := fun z => LinearMap.toContinuousLinearMap (toEuclideanLin (A z))
  let NZ := LinearMap.toContinuousLinearMap (toEuclideanLin Zᵀ)
  let c := fun z : EuclideanSpace ℝ (Fin n) => fun i : p.active_set x =>
    if i.1 ∈ τ then p.equality_constraints i z else p.inequality_constraints i z
  let Mx := (Jz x).prod NZ
  let Rz := fun z : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 (c z), NZ (z - x))
  have hfirst : HasStrictFDerivAt (fun z => WithLp.toLp 2 (c z)) (Jz x) x := by
    rw [hasStrictFDerivAt_euclidean]
    exact LICQ_strictfderiv_Ax_elem c rfl gradc rfl A rfl Jz rfl conte conti
  have hsecond : HasStrictFDerivAt (fun z => NZ (z - x)) NZ x := by
    simpa only [map_sub] using (NZ.hasStrictFDerivAt (x := x)).sub_const (NZ x)
  have hR : HasStrictFDerivAt Rz Mx x := hfirst.prodMk hsecond
  have hR0 : Rz x = 0 := by
    apply Prod.ext
    · apply WithLp.ofLp_injective
      ext i
      change c x i = 0
      by_cases hi : i.1 ∈ τ
      · simpa [c, hi] using xf.2.1 i hi
      · obtain hiτ | hiσ := Finset.mem_union.mp i.2
        · exact False.elim (hi hiτ)
        · simpa [c, hi] using (Finset.mem_filter.mp hiσ).2
    · simp [Rz]
  have hker : LinearMap.ker Mx.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz1 : Jz x z = 0 := congrArg Prod.fst hz
    have hz2 : NZ z = 0 := congrArg Prod.snd hz
    have hAz : Ax *ᵥ z.ofLp = 0 := by
      change (toEuclideanLin Ax z).ofLp = 0
      change (Jz x z).ofLp = 0
      rw [hz1]; rfl
    have hZz : Zᵀ *ᵥ z.ofLp = 0 := by
      change (NZ z).ofLp = 0
      rw [hz2]; rfl
    exact LICQ_injM (x := x) z m Z Ax rfl hmlen hArank hZrank hAZ ⟨hAz, hZz⟩
  have hsurj : LinearMap.range Mx.toLinearMap = ⊤ := by
    apply (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank ?_).mp hker
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_coe]
    change n = m + (n - m)
    omega
  have hbij : Function.Bijective Mx := ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩
  let e := ContinuousLinearEquiv.ofBijective Mx hker hsurj
  have hRe : HasStrictFDerivAt Rz (e : _ →L[ℝ] _) x := hR
  let inv := hRe.localInverse Rz e x
  have hinv0 : inv 0 = x := by simpa [inv, hR0] using hRe.localInverse_apply_image
  have hinv : HasFDerivAt inv (e.symm : _ →L[ℝ] _) 0 := by
    simpa [inv, hR0] using hRe.to_localInverse.hasFDerivAt
  let γ := fun t : ℝ => inv (t • Mx v)
  have hγ0 : γ 0 = x := by simpa [γ] using hinv0
  have hγ : HasDerivAt γ v 0 := by
    have ht : HasDerivAt (fun t : ℝ => t • Mx v) (Mx v) 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Mx v)
    have hbase : HasFDerivAt inv (e.symm : _ →L[ℝ] _) ((fun t : ℝ => t • Mx v) 0) := by
      simpa using hinv
    have h := hbase.comp_hasDerivAt 0 ht
    simpa [γ, ← show e v = Mx v from rfl] using h
  have hright : ∀ᶠ t : ℝ in 𝓝 0, Rz (γ t) = t • Mx v := by
    have ht : Tendsto (fun t : ℝ => t • Mx v) (𝓝 0) (𝓝 (Rz x)) := by
      have hc : Continuous (fun t : ℝ => t • Mx v) := continuous_id.smul continuous_const
      simpa [hR0] using hc.tendsto (0 : ℝ)
    exact ht.eventually hRe.eventually_right_inverse
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have htpos : ∀ k, 0 < t k := by intro k; dsimp [t]; positivity
  have hγlim : Tendsto (fun k => γ (t k)) atTop (𝓝 x) := by
    simpa [hγ0] using hγ.continuousAt.tendsto.comp ht
  obtain ⟨ε, hε, hinactive⟩ := LICQ_inactive_nhds x xf conti
  have hnear := hγlim.eventually (Metric.ball_mem_nhds x hε)
  refine ⟨(fun k : ℕ => (k : ℝ) + 1), (fun k => γ (t k) - x), ?_,
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop, ?_⟩
  · filter_upwards [ht.eventually hright, hnear] with k hk hnk
    have hcoords (i : p.active_set x) : c (γ (t k)) i = t k * inner ℝ (gradc x i) v := by
      have h := congrArg (fun q => q.1.ofLp i) hk
      simpa [Rz, Mx, Jz, Ax, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, mul_comm] using h
    have hpoint : p.FeasPoint (γ (t k)) := by
      refine ⟨by rw [hdomain]; trivial, ?_, ?_⟩
      · intro i hi
        have hia : i ∈ p.active_set x := equality_constraint_active_set x hi
        have h := hcoords ⟨i, hia⟩
        simpa [c, gradc, hi, hv.1 i hi] using h
      · intro i hi
        by_cases hia : i ∈ p.active_set x
        · have hiτ : i ∉ τ := by
            intro hiτ
            have : i ∈ τ ∩ σ := Finset.mem_inter.mpr ⟨hiτ, hi⟩
            simpa [p.eq_ine_not_intersect] using this
          have h := hcoords ⟨i, hia⟩
          have hp := mul_nonneg (htpos k).le (hv.2 i (Finset.mem_inter.mpr ⟨hi, hia⟩))
          have hrow : p.inequality_constraints i (γ (t k)) =
              t k * inner ℝ (gradient (p.inequality_constraints i) x) v := by
            simpa [c, gradc, hiτ] using h
          rw [hrow]
          exact hp
        · exact (hinactive i (Finset.mem_sdiff.mpr ⟨hi, hia⟩) _ hnk).le
    have hsum : x + (γ (t k) - x) = γ (t k) := by abel
    simpa only [hsum] using hpoint
  · have htwithin : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall htpos⟩
    have hlim := hγ.tendsto_slope_zero_right.comp htwithin
    simpa [Function.comp_def, hγ0, t] using hlim
theorem LICQ_linearized_feasible_directions_eq_posTangentCone
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.equality_constraints i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.inequality_constraints i) x)
    (LIx : p.LICQ x) (hdomain : p.domain = univ) :
    p.linearized_feasible_directions x = legacyPosTangentConeAt p.FeasSet x := by
  exact Set.Subset.antisymm
    (LICQ_linearized_feasible_directions_sub_posTangentCone x xf conte conti LIx hdomain)
    (linearized_feasible_directions_contain_tagent_cone xf
      (fun i hi => (conte i hi).differentiableAt_one)
      (fun i hi => (conti i hi).differentiableAt_one))

theorem first_order_neccessary_LICQ
    (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p1.equality_constraints i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (p1.inequality_constraints i) loc)
    (hLICQ : p1.LICQ loc) (hdomain : p1.domain = univ) :
    p1.FeasPoint loc ∧ (∃ (lambda1 : τ → ℝ) (lambda2 : σ → ℝ),
    gradient (fun m ↦ p1.Lagrange_function m lambda1 lambda2) loc = 0 ∧
    (∀ j : σ, lambda2 j ≥ 0) ∧ ∀ j : σ, lambda2 j * p1.inequality_constraints j loc = 0) := by
  apply first_order_neccessary_general p1 loc hl hf conte conti
  exact LICQ_linearized_feasible_directions_eq_posTangentCone loc hl.1 conte conti hLICQ hdomain
end OptlibRecovery.Constrained


namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem InnerProductSpace Set Filter
open scoped Topology
noncomputable section
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}

theorem Linear_linearized_feasible_directions_eq_posTangentCone
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x)
    (Lx : p.LinearCQ x) (hdomain : p.domain = univ) :
    p.linearized_feasible_directions x = legacyPosTangentConeAt p.FeasSet x := by
  classical
  apply Set.Subset.antisymm
  · intro v hv
    choose ae be hae hge using (fun i : τ => LinearCQ_linear_constraint_gradient_eq x Lx i i.2)
    choose ai bi hai hgi using (fun i : (p.active_set x ∩ σ : Finset ℕ) =>
      LinearCQ_linear_constraint_gradient_ineq x Lx i i.2)
    let mkAff (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
        EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
      { toFun := fun y => inner ℝ u y + b
        linear := (toDual ℝ _ u).toLinearMap
        map_vadd' := by
          intro y z
          simp only [vadd_eq_add, inner_add_right, ContinuousLinearMap.coe_coe,
            toDual_apply_apply]
          ring }
    let a := fun i : τ => mkAff (ae i) (be i)
    let c := fun i : (p.active_set x ∩ σ : Finset ℕ) => mkAff (ai i) (bi i)
    let g := fun i : (σ \ p.active_set x : Finset ℕ) => p.inequality_constraints i
    have he (i : τ) : a i x = 0 := by
      change inner ℝ (ae i) x + be i = 0
      simpa only [hae i] using xf.2.1 i i.2
    have hev (i : τ) : (a i).linear v = 0 := by
      change inner ℝ (ae i) v = 0
      rw [← hge i]
      exact hv.1 i i.2
    have ha (i : (p.active_set x ∩ σ : Finset ℕ)) : c i x = 0 := by
      change inner ℝ (ai i) x + bi i = 0
      have hz : p.inequality_constraints i x = 0 := by
        obtain ⟨hia, hiσ⟩ := Finset.mem_inter.mp i.2
        obtain hiτ | hi0 := Finset.mem_union.mp hia
        · have : i.1 ∈ τ ∩ σ := Finset.mem_inter.mpr ⟨hiτ, hiσ⟩
          exfalso
          simpa [p.eq_ine_not_intersect] using this
        · exact (Finset.mem_filter.mp hi0).2
      simpa only [hai i] using hz
    have hav (i : (p.active_set x ∩ σ : Finset ℕ)) : 0 ≤ (c i).linear v := by
      change 0 ≤ inner ℝ (ai i) v
      rw [← hgi i]
      exact hv.2 i (by simpa only [Finset.inter_comm] using i.2)
    have hg (i : (σ \ p.active_set x : Finset ℕ)) : ContinuousAt (g i) x :=
      (conti i (Finset.mem_sdiff.mp i.2).1).continuousAt
    have hpos (i : (σ \ p.active_set x : Finset ℕ)) : 0 < g i x := by
      have hiσ := (Finset.mem_sdiff.mp i.2).1
      have hnot := (Finset.mem_sdiff.mp i.2).2
      have hne : p.inequality_constraints i x ≠ 0 := by
        intro hz
        apply hnot
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiσ, hz⟩)
      exact lt_of_le_of_ne (xf.2.2 i hiσ) (Ne.symm hne)
    obtain ⟨δ, hδ, hray⟩ := exists_pos_forall_mem_feasible_ray (s := p.domain) a c g
      (by rw [hdomain]; exact Filter.univ_mem) he hev ha hav hg hpos
    let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (δ / ((k : ℝ) + 1)) • v
    let scale : ℕ → ℝ := fun k => ((k : ℝ) + 1) / δ
    refine ⟨scale, d, Filter.Eventually.of_forall ?_, ?_, ?_⟩
    · intro k
      have ht : δ / ((k : ℝ) + 1) ∈ Icc 0 δ := by
        constructor
        · positivity
        · exact div_le_self hδ.le (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
      obtain ⟨hdom, heq, hact, hinact⟩ := hray _ ht
      refine ⟨hdom, ?_, ?_⟩
      · intro i hi
        have h := heq ⟨i, hi⟩
        change inner ℝ (ae ⟨i, hi⟩) (x + d k) + be ⟨i, hi⟩ = 0 at h
        simpa only [hae ⟨i, hi⟩] using h
      · intro j hj
        by_cases hja : j ∈ p.active_set x
        · have h := hact ⟨j, Finset.mem_inter.mpr ⟨hja, hj⟩⟩
          change 0 ≤ inner ℝ (ai ⟨j, Finset.mem_inter.mpr ⟨hja, hj⟩⟩) (x + d k) +
            bi ⟨j, Finset.mem_inter.mpr ⟨hja, hj⟩⟩ at h
          simpa only [hai ⟨j, Finset.mem_inter.mpr ⟨hja, hj⟩⟩] using h
        · exact (hinact ⟨j, Finset.mem_sdiff.mpr ⟨hj, hja⟩⟩).le
    · apply Tendsto.atTop_div_const hδ
      exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    · have hscale (k : ℕ) : scale k • d k = v := by
        dsimp [scale, d]
        rw [smul_smul]
        have hp : (((k : ℝ) + 1) / δ) * (δ / ((k : ℝ) + 1)) = 1 := by
          field_simp [ne_of_gt hδ, show (k : ℝ) + 1 ≠ 0 by positivity]
        rw [hp, one_smul]
      simpa only [hscale] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))
  · exact linearized_feasible_directions_contain_tagent_cone xf
      (fun i hi => (conte i hi).differentiableAt_one)
      (fun i hi => (conti i hi).differentiableAt_one)

theorem first_order_neccessary_LinearCQ
    (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p1 i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p1 i) loc)
    (hLinearCQ : p1.LinearCQ loc) (hdomain : p1.domain = univ) :
    p1.FeasPoint loc ∧ (∃ (lambda1 : τ → ℝ) (lambda2 : σ → ℝ),
    gradient (fun m ↦ p1.Lagrange_function m lambda1 lambda2) loc = 0 ∧
    (∀ j : σ, lambda2 j ≥ 0) ∧ ∀ j : σ, lambda2 j * p1.inequality_constraints j loc = 0) := by
  apply first_order_neccessary_general p1 loc hl hf conte conti
  exact Linear_linearized_feasible_directions_eq_posTangentCone loc hl.1 conte conti hLinearCQ hdomain

end
end OptlibRecovery.Constrained
