import ReasLib
import experiment.«optlib-merge».tests.KLFoundationRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
-- Supports obtained from a proximal minimizer land in the value-matched closure.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x y : E} (h : x ∈ prox[f.toEReal] y) :
    (x,f x,y-x) ∈ closure {p : E × ℝ × E |
      p.2.1 = f p.1 ∧ p.2.2 ∈ innerProductFrechetSubdifferentialAt f p.1} :=
  mem_innerProductLimitingSubdifferentialAt_iff_mem_closure.mp
    (innerProductFrechetSubdifferentialAt_subset_limiting f x
      (sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox h))
-- Original sequential graph consumer still requires convergence of objective values.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {a b : ℕ → E} {x v : E}
    (hab : ∀ n, b n ∈ innerProductLimitingSubdifferentialAt f (a n))
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 v))
    (hfa : Tendsto (f ∘ a) atTop (𝓝 (f x))) :
    v ∈ innerProductLimitingSubdifferentialAt f x := by
  have h := OptlibRecovery.KL.GraphOfSubgradientIsClosed
    (f := f) (xn := a) (un := b)
    (fun n => by simpa only [OptlibRecovery.KL.subdifferential_Graph,mem_setOf_eq,
      OptlibRecovery.Frechet.subdifferential_eq] using hab n)
    (ha.prodMk_nhds hb) hfa
  simpa only [OptlibRecovery.KL.subdifferential_Graph,mem_setOf_eq,
    OptlibRecovery.Frechet.subdifferential_eq] using h
private def peak (t : ℝ) : ℝ := if t = 0 then 1 else 0
-- Closure can contain a limit with the WRONG value coordinate: it must not be treated as a support.
example : ((0,0,0) : ℝ × ℝ × ℝ) ∈ closure {p : ℝ × ℝ × ℝ |
      p.2.1 = peak p.1 ∧ p.2.2 ∈ innerProductFrechetSubdifferentialAt peak p.1} ∧
      (0 : ℝ) ≠ peak 0 := by
  have hn (n : ℕ) : (1 : ℝ)/(n+1) ≠ 0 := by positivity
  refine ⟨mem_closure_iff_seq_limit.mpr ?_,by norm_num [peak]⟩
  refine ⟨fun n => ((1 : ℝ)/(n+1),0,0),?_,
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)⟩
  intro n
  refine ⟨?_,?_⟩
  · change 0 = peak ((1 : ℝ)/(n+1))
    exact (if_neg (hn n)).symm
  have hm : IsLocalMin peak ((1 : ℝ)/(n+1)) :=
    Eventually.of_forall (fun y => by simp only [peak,if_neg (hn n)]; split_ifs <;> norm_num)
  rw [←OptlibRecovery.Frechet.f_subdifferential_eq]
  exact OptlibRecovery.Frechet.first_order_optimality_condition peak _ hm
noncomputable section
open Set
-- No finite-distance assumption is needed for the canonical product inequality.
example : ENNReal.ofReal ((2 : ℝ)⁻¹)*(⊤ : ENNReal) ≥ ENNReal.ofReal 1 :=
  OptlibRecovery.KL.const_mul_edist_ge_one (by norm_num) le_top
-- Zero and natural-index boundary cases remain covered.
example : deriv (fun t : ℝ => (0 : ℝ)⁻¹*t) 3 = 0 ∧
    ENNReal.ofReal (1 / ((0 : ℕ)+1 : ℝ)) = (1 : ENNReal) := by
  constructor
  · rw [OptlibRecovery.KL.deriv_of_const_mul_func]
    exact inv_zero
  · calc
      _ = 1 / ((0 : ENNReal)+1) := by
        simpa only [Nat.cast_zero] using OptlibRecovery.KL.one_div_type_trans 0
      _ = 1 := by norm_num
-- Constant-value extraction is purely set-theoretic; no metric or linear structure on the domain.
example {X : Type*} (s : Set X) (h : s.Nonempty) :
    ∃ c : ℝ, ∀ x ∈ s, (fun _ : X => 7) x = c :=
  OptlibRecovery.KL.exist_constant_value (fun _ => 7) (fun _ _ _ _ => rfl) h
