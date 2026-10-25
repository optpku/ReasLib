import experiment.«optlib-merge».tests.ClosedConeRecovery
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
noncomputable section
open Finset Set Filter Topology InnerProductSpace
namespace OptlibRecovery.FarkasAux
open OptlibRecovery.Conic OptlibRecovery.ClosedCone
variable {τ σ:Finset ℕ} {n:ℕ}
lemma polyhedra_iff_cone {σ:Finset ℕ} : ∀b:ℕ→EuclideanSpace ℝ (Fin n),
    {z | ∃mu:σ→ℝ,(∀i,0≤mu i) ∧ z=∑i,mu i • b i}=cone σ b := by
  intro b
  rw [←cone_trans σ b]
  ext z
  constructor
  · rintro ⟨mu,hm,hz⟩
    refine ⟨mu,hm,?_⟩
    simpa only [Function.comp_def,coe] using hz.symm
  · rintro ⟨mu,hm,hz⟩
    refine ⟨mu,hm,?_⟩
    simpa only [Function.comp_def,coe] using hz.symm

-- The original a<0 binder is deliberately retained although the canonical limit proof is stronger.
set_option linter.unusedVariables false in
private lemma leq_tendsto_zero {a x:ℝ} (ha:a<0) (h:∀t>0,t*x>a) : 0≤x := by
  have ht : Tendsto (fun t:ℝ=>a/t) atTop (𝓝 0) :=
    (tendsto_id:Tendsto (fun t:ℝ=>t) atTop atTop).const_div_atTop a
  apply le_of_tendsto ht
  filter_upwards [(tendsto_id:Tendsto (fun t:ℝ=>t) atTop atTop).eventually_gt_atTop 0] with t hp
  exact ((div_lt_iff₀ hp).mpr (by simpa only [mul_comm] using h t hp)).le

private lemma geq_tendsto_zero {a x:ℝ} (ha:a<0) (h:∀t<0,t*x>a) : 0≥x := by
  have hn : 0≤-x := leq_tendsto_zero ha (fun t ht=>by
    have hh := h (-t) (neg_neg_of_pos ht)
    nlinarith)
  linarith

private lemma decompose_pn : ∀lam:τ→ℝ,∃lamp lamn:ℕ→ℝ,
    ∀i:τ,0≤lamp i ∧ 0≤lamn i ∧ lam i=lamp i-lamn i := by
  intro lam
  let g:ℕ→ℝ:=fun j=>if hj:j∈τ then lam ⟨j,hj⟩ else 0
  refine ⟨fun j=>(g j)⁺,fun j=>(g j)⁻,?_⟩
  intro i
  refine ⟨posPart_nonneg _,negPart_nonneg _,?_⟩
  simpa only [g,dif_pos i.property] using (posPart_sub_negPart (lam i)).symm

private lemma shift_sum (τ:Finset ℕ) (m:ℕ) (f:ℕ→EuclideanSpace ℝ (Fin n)) :
    (∑i:τ,f i)=(∑i:(Finset.image (fun j=>j+m) τ),f (i-m)) := by
  rw [Finset.sum_coe_sort τ f,
    Finset.sum_coe_sort (Finset.image (fun j=>j+m) τ) (fun i:ℕ=>f (i-m)),Finset.sum_image]
  · simp
  · intro i hi j hj he
    exact Nat.add_right_cancel he

private lemma shift_not_in (τ:Finset ℕ) (m:ℕ) (hm:∀i:τ,i<m) : m∉τ := by
  intro hi
  exact (lt_irrefl m) (hm ⟨m,hi⟩)

private lemma mem_lt_m {m i:ℕ} {σ τ:Finset ℕ} (he:(τ∪σ).Nonempty)
    (hm:m=(Finset.max' (τ∪σ) he).succ) : i∈τ∪σ→i<m := by
  intro hi
  rw [hm]
  exact Nat.lt_succ_of_le (Finset.le_max' (τ∪σ) i hi)

private lemma exist_of_mem_shift {x m:ℕ} {τ:Finset ℕ} :
    x∈Finset.image (fun j=>j+m) τ→∃a:τ,x=a+m := by
  intro hx
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
  exact ⟨⟨a,ha⟩,he.symm⟩

private lemma s_inter_t1_empty {m:ℕ} {σ τ:Finset ℕ} (he:(τ∪σ).Nonempty)
    (hm:m=(Finset.max' (τ∪σ) he).succ) : σ∩Finset.image (fun j=>j+m) τ=∅ := by
  apply Finset.disjoint_iff_inter_eq_empty.mp
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hy
  have hl := mem_lt_m he hm (Finset.mem_union.mpr (Or.inr hx))
  omega

private lemma s_inter_t2_empty {m:ℕ} {σ τ:Finset ℕ} (he:(τ∪σ).Nonempty)
    (hm:m=(Finset.max' (τ∪σ) he).succ) : σ∩Finset.image (fun j=>j+2*m) τ=∅ := by
  apply Finset.disjoint_iff_inter_eq_empty.mp
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hy
  have hl := mem_lt_m he hm (Finset.mem_union.mpr (Or.inr hx))
  omega

private lemma t1_inter_t2_empty {m:ℕ} {σ τ:Finset ℕ} (he:(τ∪σ).Nonempty)
    (hm:m=(Finset.max' (τ∪σ) he).succ) :
    Finset.image (fun j=>j+m) τ∩Finset.image (fun j=>j+2*m) τ=∅ := by
  apply Finset.disjoint_iff_inter_eq_empty.mp
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,heqa⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,heqb⟩ := Finset.mem_image.mp hy
  have hl := mem_lt_m he hm (Finset.mem_union.mpr (Or.inl ha))
  omega
end OptlibRecovery.FarkasAux
