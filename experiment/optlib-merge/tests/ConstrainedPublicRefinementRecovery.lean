import ReasLib.Optimization.Constraints.Qualification
import ReasLib.Optimization.Optimality.KKT
import ReasLib.Analysis.Normed.Convergence
import «experiment».«optlib-merge».tests.ConstrainedCompletionRecovery
import Mathlib.Tactic
noncomputable section
open Set Filter InnerProductSpace Topology
namespace OptlibRecovery.ConstrainedPublic
open Constrained Constrained.Constrained_OptimizationProblem
variable {n : ℕ} {τ σ : Finset ℕ}

theorem first_order_neccessary_general
    (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p1.equality_constraints i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p1.inequality_constraints i) loc)
    (h : p1.linearized_feasible_directions loc = legacyPosTangentConeAt p1.FeasSet loc) :
    p1.FeasPoint loc ∧ ∃ (lam : τ → ℝ) (mu : σ → ℝ),
      gradient (fun z => p1.Lagrange_function z lam mu) loc = 0 ∧
        (∀ j : σ, mu j ≥ 0) ∧ ∀ j : σ, mu j*p1.inequality_constraints j loc = 0 := by
  classical
  have hCQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ i : τ, inner ℝ (gradient (p1.equality_constraints i) loc) v = 0) →
      (∀ j : σ, p1.inequality_constraints j loc = 0 →
        0 ≤ inner ℝ (gradient (p1.inequality_constraints j) loc) v) →
      v ∈ posTangentConeAt p1.FeasSet loc := by
    intro v he hi
    apply legacyPosTangentConeAt_subset
    rw [←h]
    refine ⟨fun i hit => he ⟨i,hit⟩,?_⟩
    intro j hj
    obtain ⟨hjσ,hja⟩ := Finset.mem_inter.mp hj
    have hjt : j ∉ τ := by
      intro hit
      have hj := Finset.mem_inter.mpr ⟨hit,hjσ⟩
      simpa [p1.eq_ine_not_intersect] using hj
    have hz : p1.inequality_constraints j loc = 0 := by
      exact (Finset.mem_filter.mp ((Finset.mem_union.mp hja).resolve_left hjt)).2
    exact hi ⟨j,hjσ⟩ hz
  obtain ⟨lam,mu,hs,hmu,hcomp⟩ :=
    hl.2.exists_lagrange_multipliers_of_constraint_qualification (hf loc).hasGradientAt
      (fun i : τ => p1.equality_constraints i) (fun j : σ => p1.inequality_constraints j)
      (fun i => gradient (p1.equality_constraints i) loc)
      (fun j => gradient (p1.inequality_constraints j) loc)
      (fun i => (conte i i.property).differentiableAt_one.hasGradientAt)
      (fun j => (conti j j.property).differentiableAt_one.hasGradientAt) hCQ
  exact ⟨hl.1,lam,mu,hs.gradient,hmu,hcomp⟩

/-- Representation transport to the exact pinned4.13 sequence cone. -/
private lemma legacy_cone_of_curve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} {x v : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (hγ : HasDerivAt γ v 0)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ F) : v ∈ legacyPosTangentConeAt F x := by
  let t : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun k => by change 0 < 1/((k:ℝ)+1); positivity)⟩
  refine ⟨fun k => (k:ℝ)+1,fun k => γ (t k)-x,?_,?_,?_⟩
  · simpa only [add_sub_cancel] using ht.eventually hF
  · exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  · simpa only [Function.comp_def,h0,t,one_div,inv_inv,zero_add] using
      hγ.tendsto_slope_zero_right.comp ht
end OptlibRecovery.ConstrainedPublic


namespace OptlibRecovery.ConstrainedPublic
open Constrained Constrained.Constrained_OptimizationProblem
open Set Filter InnerProductSpace Topology
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
include p in
private lemma not_mem_equality_of_mem_inequality {j : ℕ} (hj : j ∈ σ) : j ∉ τ := by
  intro he
  have h := Finset.mem_inter.mpr ⟨he,hj⟩
  simpa [p.eq_ine_not_intersect] using h

private theorem licq_feasible_curve
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p.equality_constraints i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p.inequality_constraints i) x)
    (LIx : p.LICQ x) (hdomain : p.domain = univ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ p.linearized_feasible_directions x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ p.FeasSet := by
  classical
  let I := τ ⊕ {j : σ // p.inequality_constraints j x = 0}
  let e : I → p.active_set x := fun a => match a with
    | .inl i => ⟨i,Finset.mem_union_left _ i.property⟩
    | .inr j => ⟨j.val,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨j.val.property,j.property⟩)⟩
  have he : Function.Injective e := by
    intro a b hab
    have hab' := congrArg Subtype.val hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change (i:ℕ) = (j:ℕ) at hab'
        exact congrArg Sum.inl (Subtype.ext hab')
      | inr j =>
        change (i:ℕ) = (j.val:ℕ) at hab'
        exact False.elim ((not_mem_equality_of_mem_inequality (p:=p) j.val.property)
          (by simpa only [←hab'] using i.property))
    | inr i =>
      cases b with
      | inl j =>
        change (i.val:ℕ) = (j:ℕ) at hab'
        exact False.elim ((not_mem_equality_of_mem_inequality (p:=p) i.val.property)
          (by simpa only [hab'] using j.property))
      | inr j =>
        change (i.val:ℕ) = (j.val:ℕ) at hab'
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext hab'))
  let dc := fun i : τ => gradient (p.equality_constraints i) x
  let dg := fun j : σ => gradient (p.inequality_constraints j) x
  have hLI : LinearIndependent ℝ (Sum.elim dc (fun j : {j : σ // p.inequality_constraints j x = 0} => dg j)) := by
    have h := LIx.comp e he
    change LinearIndependent ℝ (fun a : I => if (e a).val ∈ τ then
      gradient (p.equality_constraints (e a).val) x else
        gradient (p.inequality_constraints (e a).val) x) at h
    have hid : (fun a : I => if (e a).val ∈ τ then
        gradient (p.equality_constraints (e a).val) x else
          gradient (p.inequality_constraints (e a).val) x) = Sum.elim dc (fun j : {j : σ // p.inequality_constraints j x = 0} => dg j.val) := by
      funext a
      cases a with
      | inl i => simp [e,dc,i.property]
      | inr j => simp [e,dg,not_mem_equality_of_mem_inequality (p:=p) j.val.property]
    rwa [hid] at h
  have hc (i : τ) : HasStrictFDerivAt (p.equality_constraints i) (toDualMap ℝ _ (dc i)) x := by
    exact (conte i i.property).hasStrictFDerivAt'
      (conte i i.property).differentiableAt_one.hasGradientAt.hasFDerivAt (by norm_num)
  have hg (j : σ) (_hj : p.inequality_constraints j x = 0) :
      HasStrictFDerivAt (p.inequality_constraints j) (toDualMap ℝ _ (dg j)) x := by
    exact (conti j j.property).hasStrictFDerivAt'
      (conti j j.property).differentiableAt_one.hasGradientAt.hasFDerivAt (by norm_num)
  have hvc : ∀ i : τ, inner ℝ (dc i) v = 0 := fun i => hv.1 i i.property
  have hvg : ∀ j : σ, p.inequality_constraints j x = 0 → 0 ≤ inner ℝ (dg j) v := by
    intro j hj
    exact hv.2 j (Finset.mem_inter.mpr ⟨j.property,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨j.property,hj⟩)⟩)
  have h := exists_feasible_curve_of_linearIndependent p.domain
    (fun i : τ => p.equality_constraints i) (fun j : σ => p.inequality_constraints j)
    x dc dg (by simpa only [hdomain,interior_univ,mem_univ] using True.intro)
    (fun i => xf.2.1 i i.property) (fun j => xf.2.2 j j.property)
    hc hg (fun j _ => (conti j j.property).continuousAt) hLI v hvc hvg
  obtain ⟨γ,h0,hγ,hF⟩ := h
  refine ⟨γ,h0,hγ,?_⟩
  filter_upwards [hF] with t ht
  exact ⟨ht.1,fun i hi => ht.2.1 ⟨i,hi⟩,fun j hj => ht.2.2 ⟨j,hj⟩⟩

theorem LICQ_linearized_feasible_directions_sub_posTangentCone
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p.equality_constraints i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p.inequality_constraints i) x)
    (LIx : p.LICQ x) (hdomain : p.domain = univ) :
    p.linearized_feasible_directions x ⊆ legacyPosTangentConeAt p.FeasSet x := by
  intro v hv
  obtain ⟨γ,h0,hγ,hF⟩ := licq_feasible_curve x xf conte conti LIx hdomain v hv
  exact legacy_cone_of_curve h0 hγ hF

theorem LICQ_linearized_feasible_directions_eq_posTangentCone
    (x : EuclideanSpace ℝ (Fin n)) (xf : x ∈ p.FeasSet)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p.equality_constraints i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p.inequality_constraints i) x)
    (LIx : p.LICQ x) (hdomain : p.domain = univ) :
    p.linearized_feasible_directions x = legacyPosTangentConeAt p.FeasSet x := by
  exact Set.Subset.antisymm
    (LICQ_linearized_feasible_directions_sub_posTangentCone x xf conte conti LIx hdomain)
    (Constrained.linearized_feasible_directions_contain_tagent_cone xf
      (fun i hi => (conte i hi).differentiableAt_one)
      (fun i hi => (conti i hi).differentiableAt_one))

theorem first_order_neccessary_LICQ
    (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p1.equality_constraints i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p1.inequality_constraints i) loc)
    (hLICQ : p1.LICQ loc) (hdomain : p1.domain = univ) :
    p1.FeasPoint loc ∧ ∃ (lam : τ → ℝ) (mu : σ → ℝ),
      gradient (fun z => p1.Lagrange_function z lam mu) loc = 0 ∧
        (∀ j : σ, mu j ≥ 0) ∧ ∀ j : σ, mu j*p1.inequality_constraints j loc = 0 := by
  exact first_order_neccessary_general p1 loc hl hf conte conti
    (LICQ_linearized_feasible_directions_eq_posTangentCone loc hl.1 conte conti hLICQ hdomain)

theorem first_order_neccessary_LinearCQ
    (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1:ℕ) (p1.equality_constraints i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1:ℕ) (p1.inequality_constraints i) loc)
    (hLinearCQ : p1.LinearCQ loc) (hdomain : p1.domain = univ) :
    p1.FeasPoint loc ∧ ∃ (lam : τ → ℝ) (mu : σ → ℝ),
      gradient (fun z => p1.Lagrange_function z lam mu) loc = 0 ∧
        (∀ j : σ, mu j ≥ 0) ∧ ∀ j : σ, mu j*p1.inequality_constraints j loc = 0 := by
  exact first_order_neccessary_general p1 loc hl hf conte conti
    (Constrained.Linear_linearized_feasible_directions_eq_posTangentCone loc hl.1 conte conti hLinearCQ hdomain)
end OptlibRecovery.ConstrainedPublic


namespace OptlibRecovery.ConstrainedPublic
open Constrained Constrained.Constrained_OptimizationProblem
open Set Filter InnerProductSpace Topology
variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
lemma comap2 (hv : v ≠ 0) :
    comap (fun z : EuclideanSpace ℝ (Fin n) => if ‖z‖ = 0 then v else ‖z‖⁻¹ • (z-v))
      (𝓝 0) ≤ 𝓝 v := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => if ‖z‖ = 0 then v else ‖z‖⁻¹ • (z-v)
  have hφ : Tendsto φ (comap φ (𝓝 0)) (𝓝 0) := tendsto_comap
  have hnormφ : Tendsto (fun z => ‖φ z‖) (comap φ (𝓝 0)) (𝓝 0) := by
    simpa only [norm_zero] using hφ.norm
  have hsmall : ∀ᶠ z in comap φ (𝓝 0), ‖φ z‖ < ‖v‖ :=
    hnormφ.eventually_lt_const (norm_pos_iff.mpr hv)
  have hne : ∀ᶠ z in comap φ (𝓝 0), z ≠ 0 := by
    filter_upwards [hsmall] with z hz
    intro he
    subst z
    exact (lt_irrefl ‖v‖) (by simpa only [φ,norm_zero,ite_true] using hz)
  have hr : Tendsto (fun z => ‖z-v‖/‖z‖) (comap φ (𝓝 0)) (𝓝 0) := by
    apply (show Tendsto (fun z => ‖φ z‖) _ (𝓝 0) by simpa only [norm_zero] using hφ.norm).congr'
    filter_upwards [hne] with z hz
    simp [φ,hz,norm_smul,div_eq_inv_mul]
  have hh := tendsto_of_norm_sub_div_norm_tendsto_zero hne hr
  simpa only [Filter.Tendsto,Filter.map_id] using hh

variable {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
lemma LICQ_tendsto {x : EuclideanSpace ℝ (Fin n)} {m N : ℕ}
    {Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n-m) → ℝ)}
    {Rz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (p.active_set x) × (Fin (n-m) → ℝ)}
    {Rt : ℝ → EuclideanSpace ℝ (p.active_set x) × (Fin (n-m) → ℝ)}
    {d : ℕ → EuclideanSpace ℝ (Fin n)}
    (v : EuclideanSpace ℝ (Fin n)) (vne0 : v ≠ 0)
    (Rteq : Rt = fun t => t • Mx v) (Rxeq0 : Rz x = 0)
    (hfd : ∀ i ≥ N, Rz (d i) = Rt (1/(i:ℝ)))
    (dtend : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ b : ℕ, a ≤ b → ‖d b-x‖ < ε)
    (Mxbij : Function.Bijective Mx)
    (deriv : Tendsto ((fun y => ‖y-x‖⁻¹*‖Rz y-Rz x-Mx (y-x)‖) ∘ d) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ => (i:ℝ) • (d i-x)) atTop (𝓝 v) := by
  obtain ⟨C,hC⟩ := (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz Mx).mp Mxbij |>.2
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun i => (i:ℝ) • (d i-x)
  have hAv : Mx v ≠ 0 := fun he => vne0 (Mxbij.injective (by simpa using he))
  have hne : ∀ᶠ i in atTop, u i ≠ 0 := by
    filter_upwards [eventually_ge_atTop (N+1)] with i hi
    have hin : (i:ℝ) ≠ 0 := by
      have hip : 0 < i := by omega
      exact_mod_cast (Nat.ne_of_gt hip)
    have hdi : d i ≠ x := by
      intro he
      have h := hfd i (by omega)
      rw [he,Rxeq0,Rteq] at h
      exact (smul_ne_zero (one_div_ne_zero hin) hAv) h.symm
    exact smul_ne_zero hin (sub_ne_zero.mpr hdi)
  apply hC.tendsto_of_dist_div_norm_tendsto_zero hne
  apply deriv.congr'
  filter_upwards [eventually_ge_atTop (N+1),hne] with i hi hni
  have hin : (i:ℝ) ≠ 0 := by
    have hip : 0 < i := by omega
    exact_mod_cast (Nat.ne_of_gt hip)
  have hnorm : ‖d i-x‖ ≠ 0 := by
    intro he
    apply hni
    simp only [u,norm_eq_zero.mp he,smul_zero]
  have heq : Mx (u i)-Mx v = -(i:ℝ) • (Rz (d i)-Rz x-Mx (d i-x)) := by
    rw [hfd i (by omega),Rteq,Rxeq0,sub_zero]
    change Mx ((i:ℝ) • (d i-x))-Mx v = _
    rw [map_smul,smul_sub,smul_smul,neg_mul,mul_one_div_cancel hin,neg_one_smul]
    module
  rw [Function.comp_def,dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,
    abs_neg,abs_of_nonneg (Nat.cast_nonneg i),show ‖u i‖ = (i:ℝ)*‖d i-x‖ by
      simp only [u,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg i)]]
  field_simp [hin,hnorm]
end OptlibRecovery.ConstrainedPublic
