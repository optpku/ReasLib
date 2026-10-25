import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
import «experiment».«optlib-merge».tests.SGMFiniteRecovery
noncomputable section
open Set InnerProductSpace Finset
namespace OptlibRecovery.SGMPublic
open OptlibRecovery.SubgradientView OptlibRecovery.SubgradientMethod
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {G : NNReal}

theorem norm_bound (h : LipschitzWith G f) :
    ∀ ⦃x : E⦄ ⦃g⦄,g∈SubderivAt f x → ‖g‖≤G := by
  intro x g hg
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hg
  simpa only [(toDualMap ℝ E).norm_map] using h.norm_le_of_mem_subdifferentialAt hg

variable (xm x₀ : E) {alg : subgradient_method f x₀}

theorem running_best_bound : ∀ k : ℕ,
    2*(∑ i∈Finset.range (k+1),alg.a i)*
      (sInf {v | ∃ i∈Finset.range (k+1),f (alg.x i)=v}-f xm) ≤
    ‖x₀-xm‖^2+(alg.G:ℝ)^2*∑ i∈Finset.range (k+1),(alg.a i)^2 := by
  intro k
  have h := subgradient_running_best_bound (k+1) (Nat.succ_pos k)
    (fun i _ => (alg.ha i).le) (fun i _ => by simpa only [SubderivAt_eq] using alg.hg i)
    (fun i _ => alg.update i) alg.G (fun i _ => norm_bound alg.lipschitz (alg.hg i)) xm
  simpa only [alg.initial] using h

theorem fixed_step [CompleteSpace E] {t : ℝ} (ha' : ∀ n : ℕ,alg.a n=t) : ∀ k : ℕ,
    sInf {f (alg.x i) | i∈Finset.range (k+1)}-f xm ≤
      ‖x₀-xm‖^2/(2*(k+1)*t)+(alg.G:ℝ)^2*t/2 := by
  intro k
  have ht : 0<t := by simpa only [ha'] using alg.ha 0
  have h := subgradient_running_best_fixed_step (k+1) (Nat.succ_pos k) ht
    (fun i _ => by simpa only [SubderivAt_eq] using alg.hg i)
    (fun i _ => by simpa only [ha'] using alg.update i)
    alg.G (fun i _ => norm_bound alg.lipschitz (alg.hg i)) xm
  simpa only [alg.initial,Nat.cast_add,Nat.cast_one] using h

theorem fixed_distance [CompleteSpace E] {s : ℝ} (hm : IsMinOn f univ xm)
    (ha' : ∀ n : ℕ,alg.a n*‖alg.g n‖=s) (hs : 0<s) : ∀ k : ℕ,
    sInf {v | ∃ i∈Finset.range (k+1),f (alg.x i)=v}-f xm ≤
      (alg.G:ℝ)*‖x₀-xm‖^2/(2*(k+1)*s)+(alg.G:ℝ)*s/2 := by
  intro k
  have h := subgradient_running_best_fixed_distance (k+1) (Nat.succ_pos k)
    (fun i _ => (alg.ha i).le) (fun i _ => by simpa only [SubderivAt_eq] using alg.hg i)
    (fun i _ => alg.update i) alg.G (fun i _ => norm_bound alg.lipschitz (alg.hg i))
    xm (fun i _ => hm (mem_univ (alg.x i))) s hs (fun i _ => ha' i)
  simpa only [alg.initial,Nat.cast_add,Nat.cast_one] using h
end OptlibRecovery.SGMPublic
