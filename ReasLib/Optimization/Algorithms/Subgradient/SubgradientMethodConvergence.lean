/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section
noncomputable section
open Set Filter Topology Finset
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diminishing subgradient steps with divergent total weight make the finite best
objective values tend to any comparison value bounding the trajectory from below.
Only selected supports and their bounds are needed; zero steps are permitted. -/
theorem subgradient_best_value_tendsto {f:E→ℝ} {x g:ℕ→E} {a:ℕ→ℝ} {G:NNReal}
    (ha:∀i,0≤a i) (hg:∀i,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate:∀i,x (i+1)=x i-a i • g i) (hbound:∀i,‖g i‖≤G)
    (z:E) (hmin:∀i,f z≤f (x i)) (ha0:Tendsto a atTop (𝓝 0))
    (hsum:Tendsto (fun n=>∑ i∈Finset.range n,a i) atTop atTop) :
    Tendsto (fun k=>sInf {v | ∃i∈Finset.range (k+1),f (x i)=v}) atTop (𝓝 (f z)) := by
  let B : ℕ→ℝ := fun k=>sInf {v | ∃i∈Finset.range (k+1),f (x i)=v}
  let S : ℕ→ℝ := fun n=>∑ i∈Finset.range n,a i
  let Q : ℕ→ℝ := fun n=>∑ i∈Finset.range n,(a i)^2
  have hB_le : ∀k i,i<k+1→B k≤f (x i) := by
    intro k i hi
    have hfin : {v | ∃j∈Finset.range (k+1),f (x j)=v}.Finite :=
      (Finset.finite_toSet (Finset.range (k+1))).image (fun j=>f (x j))
    exact csInf_le hfin.bddBelow ⟨i,mem_range.mpr hi,rfl⟩
  have hB_ge : ∀k,0≤B k-f z := by
    intro k
    apply sub_nonneg.mpr
    apply le_csInf
    · exact ⟨f (x 0),0,by simp,rfl⟩
    · rintro v ⟨i,hi,rfl⟩
      exact hmin i
  have hfinite : ∀k,2*S (k+1)*(B k-f z) ≤ ‖x 0-z‖^2+(G:ℝ)^2*Q (k+1) := by
    intro k
    have h := subgradient_weighted_lower_bound (k+1) (fun i _=>ha i)
      (fun i _=>hg i) (fun i _=>hupdate i) z (B k) (hB_le k)
    have he : (∑ i∈Finset.range (k+1),(a i)^2*‖g i‖^2) ≤ (G:ℝ)^2*Q (k+1) := by
      dsimp [Q]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg (g i)) (hbound i) 2) (sq_nonneg (a i))
      nlinarith
    dsimp [S]
    nlinarith [sq_nonneg ‖x (k+1)-z‖]
  have hsmall : (fun i=>(a i)^2) =o[atTop] a := by
    simpa only [pow_two,one_mul] using
      ((Asymptotics.isLittleO_one_iff ℝ).mpr ha0).mul_isBigO (Asymptotics.isBigO_refl a atTop)
  have hratio := ((hsmall.sum_range ha hsum).tendsto_div_nhds_zero).comp (tendsto_add_atTop_nat 1)
  have hS : Tendsto (fun k=>S (k+1)) atTop atTop := hsum.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k=>(‖x 0-z‖^2/S (k+1)+(G:ℝ)^2*(Q (k+1)/S (k+1)))/2)
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_div] using
      ((hS.const_div_atTop (‖x 0-z‖^2)).add (hratio.const_mul ((G:ℝ)^2))).div_const 2
  have hgap : Tendsto (fun k=>B k-f z) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hB_ge) ?_ hlim
    filter_upwards [hS.eventually_gt_atTop 0] with k hk
    calc
      _ ≤ (‖x 0-z‖^2+(G:ℝ)^2*Q (k+1))/(2*S (k+1)) := by
        apply (le_div_iff₀ (mul_pos zero_lt_two hk)).mpr
        nlinarith [hfinite k]
      _ = _ := by field_simp
  simpa only [sub_add_cancel,zero_add] using hgap.add_const (f z)
