import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
import experiment.«optlib-merge».tests.SGMDataRecovery
import experiment.«optlib-merge».tests.SGMLipschitzRecovery
noncomputable section
open Set InnerProductSpace Finset
namespace OptlibRecovery.SubgradientMethod
open OptlibRecovery.SubgradientView OptlibRecovery.SGMLipschitz
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f:E→ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma best_le (x:ℕ→E) {n i:ℕ} (hi:i<n) :
    sInf {v | ∃j∈Finset.range n, f (x j)=v} ≤ f (x i) := by
  have hfin : {v | ∃j∈Finset.range n, f (x j)=v}.Finite :=
    (Finset.finite_toSet (Finset.range n)).image (fun j => f (x j))
  exact csInf_le hfin.bddBelow ⟨i,Finset.mem_range.mpr hi,rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma best_ge (x:ℕ→E) (z:E) (hm:IsMinOn f univ z) (k:ℕ) :
    f z ≤ sInf {v | ∃j∈Finset.range (k+1), f (x j)=v} := by
  apply le_csInf
  · exact ⟨f (x 0),0,by simp,rfl⟩
  · rintro v ⟨i,hi,rfl⟩
    exact hm (mem_univ (x i))

variable (xm x₀:E) {alg:subgradient_method f x₀}
private lemma precise_bound (k:ℕ) :
    2*(∑ i∈Finset.range (k+1),alg.a i)*
      (sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f xm) ≤
    ‖x₀-xm‖^2-‖alg.x (k+1)-xm‖^2+
      ∑ i∈Finset.range (k+1),(alg.a i)^2*‖alg.g i‖^2 := by
  have h := subgradient_weighted_lower_bound (k+1) (fun i _=>(alg.ha i).le)
    (fun i _=>by simpa only [SubderivAt_eq] using alg.hg i) (fun i _=>alg.update i)
    xm (sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v})
    (fun i hi=>best_le alg.x hi)
  simpa only [alg.initial] using h

theorem subgradient_method_converge : ∀ k:ℕ,
    2*(∑ i∈Finset.range (k+1),alg.a i)*
      (sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f xm) ≤
    ‖x₀-xm‖^2+(alg.G:ℝ)^2*∑ i∈Finset.range (k+1),(alg.a i)^2 := by
  intro k
  have h := precise_bound xm x₀ (alg:=alg) k
  have he : (∑ i∈Finset.range (k+1),(alg.a i)^2*‖alg.g i‖^2) ≤
      (alg.G:ℝ)^2*∑ i∈Finset.range (k+1),(alg.a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hn := Lipschitz_to_bounded_subgradient alg.lipschitz (alg.hg i)
    have hsq := pow_le_pow_left₀ (norm_nonneg (alg.g i)) hn 2
    have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (alg.a i))
    nlinarith
  nlinarith [sq_nonneg ‖alg.x (k+1)-xm‖]

theorem subgradient_method_fix_step_size [CompleteSpace E] {t:ℝ}
    (ha':∀n:ℕ,alg.a n=t) : ∀k:ℕ,
    sInf {f (alg.x i) | i∈Finset.range (k+1)}-f xm ≤
      ‖x₀-xm‖^2/(2*(k+1)*t)+(alg.G:ℝ)^2*t/2 := by
  intro k
  have ht : 0<t := by simpa only [ha'] using alg.ha 0
  have h := subgradient_method_converge xm x₀ (alg:=alg) k
  simp only [ha',Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have hp : 0<2*((k:ℝ)+1)*t := by positivity
  calc
    _ ≤ (‖x₀-xm‖^2+(alg.G:ℝ)^2*((k:ℝ)+1)*t^2)/(2*((k:ℝ)+1)*t) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [h]
    _ = _ := by field_simp

theorem subgradient_method_fixed_distance [CompleteSpace E] {s:ℝ} (hm:IsMinOn f univ xm)
    (ha':∀n:ℕ,alg.a n*‖alg.g n‖=s) (hs:0<s) : ∀k:ℕ,
    sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f xm ≤
      (alg.G:ℝ)*‖x₀-xm‖^2/(2*(k+1)*s)+(alg.G:ℝ)*s/2 := by
  intro k
  have h := precise_bound xm x₀ (alg:=alg) k
  have he : (∑ i∈Finset.range (k+1),(alg.a i)^2*‖alg.g i‖^2)=((k:ℝ)+1)*s^2 := by
    simp only [←mul_pow,ha',Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [he] at h
  have hw : ((k:ℝ)+1)*s ≤ (alg.G:ℝ)*(∑ i∈Finset.range (k+1),alg.a i) := by
    calc
      _ = ∑ i∈Finset.range (k+1),s := by simp
      _ ≤ ∑ i∈Finset.range (k+1),(alg.G:ℝ)*alg.a i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [←ha' i]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (Lipschitz_to_bounded_subgradient alg.lipschitz (alg.hg i)) (alg.ha i).le
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hgap : 0 ≤ sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f xm :=
    sub_nonneg.mpr (best_ge alg.x xm hm k)
  have hscaled := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg alg.G)
  have hlower := mul_le_mul_of_nonneg_right hw (show 0≤2*(sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f xm) by positivity)
  have hp : 0<2*((k:ℝ)+1)*s := by positivity
  calc
    _ ≤ ((alg.G:ℝ)*‖x₀-xm‖^2+(alg.G:ℝ)*((k:ℝ)+1)*s^2)/(2*((k:ℝ)+1)*s) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [mul_nonneg (NNReal.coe_nonneg alg.G) (sq_nonneg ‖alg.x (k+1)-xm‖)]
    _ = _ := by field_simp
end OptlibRecovery.SubgradientMethod
