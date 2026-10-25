import «experiment».«optlib-merge».tests.ConstrainedLocalRecovery
import «experiment».«optlib-merge».tests.ConstrainedLinearRecovery
import ReasLib.Analysis.Calculus.Gradient.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import «experiment».«optlib-merge».tests.FarkasRecovery
import ReasLib.Analysis.Calculus.Gradient.SMul
set_option linter.unusedVariables false
noncomputable section
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Topology InnerProductSpace Set Filter Matrix
open scoped BigOperators
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
variable {v : EuclideanSpace ℝ (Fin n)}
lemma comap1 {x : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    {Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)}
    (v : EuclideanSpace ℝ (Fin n)) (vne0 : v ≠ 0)
    (Mxbij : Function.Bijective Mx) : comap (fun z ↦ ‖Mx z‖) (𝓝 0) ≤ 𝓝 0 := by
  obtain ⟨c, hc⟩ := (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz Mx).mp Mxbij |>.2
  have h := hc.comap_nhds_le 0
  rw [map_zero, ← comap_norm_nhds_zero, comap_comap] at h
  exact h

theorem local_Minimum_constraint_qualification_descent_direction' (loc : EuclideanSpace ℝ (Fin n))
    (hl : p.Local_Minimum loc) (hf : Differentiable ℝ p.objective)
    (h : p.linearized_feasible_directions loc = legacyPosTangentConeAt p.FeasSet loc) :
    ¬ ∃ d : EuclideanSpace ℝ (Fin n), d ∈ p.linearized_feasible_directions loc
      ∧ ⟪gradient p.objective loc, d⟫_ℝ < (0 : ℝ) := by
  simp only [not_exists, not_and, not_lt]
  rw [h]; apply local_Minimum_TangentCone loc hl hf

theorem local_Minimum_constraint_qualification_descent_direction'' (loc : EuclideanSpace ℝ (Fin n))
    (hl : p.Local_Minimum loc) (hf : Differentiable ℝ p.objective)
    (h : p.linearized_feasible_directions loc = legacyPosTangentConeAt p.FeasSet loc) :
    ¬ ∃ d : EuclideanSpace ℝ (Fin n), (∀ i ∈ τ, ⟪gradient (p.equality_constraints i) loc, d⟫_ℝ = 0)
      ∧ (∀ j ∈ σ ∩ p.active_set loc, ⟪gradient (p.inequality_constraints j) loc, d⟫_ℝ ≥ 0)
      ∧ (⟪gradient p.objective loc, d⟫_ℝ < (0 : ℝ)) := by
  obtain ht := local_Minimum_constraint_qualification_descent_direction' loc hl hf h
  unfold linearized_feasible_directions at ht
  simp only [mem_setOf_eq] at ht
  rintro ⟨d, hd1, hd2, hd3⟩
  exact ht ⟨d, ⟨hd1, hd2⟩, hd3⟩

lemma subtype_sum (σ τ : Finset ℕ) (f : σ → EuclideanSpace ℝ (Fin n))
    (g : (σ ∩ τ : Finset ℕ) → EuclideanSpace ℝ (Fin n))
    (h2 : ∀ i : (σ ∩ τ : Finset ℕ), g i =
      f ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
    (h3 : ∀ i : σ, i.1 ∉ τ → f i = 0) :
    ∑ i, f i = ∑ i, g i := by
  classical
  let e : (σ ∩ τ : Finset ℕ) → σ := fun i => ⟨i.1, (Finset.mem_inter.mp i.2).1⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg (fun a : σ => (a : ℕ)) hij)
  symm
  apply Fintype.sum_of_injective e he
  · intro i hi
    apply h3 i
    intro hiτ
    apply hi
    exact ⟨⟨i.1, Finset.mem_inter.mpr ⟨i.2, hiτ⟩⟩, rfl⟩
  · intro i
    exact h2 i

theorem LinearCQ_linear_constraint_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) :
    ∀ i ∈ τ, ∃ a, ∃ b, (equality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b := by
  intro i hi
  simp [LinearCQ] at Lx
  obtain Lx := (Lx).1 i ((equality_constraint_active_set x) hi) hi
  exact (IsLinear_iff' _).mp Lx

theorem LinearCQ_linear_constraint_gradient_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) :
    ∀ i ∈ τ, ∃ a, ∃ b, ((equality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b) ∧
    gradient (equality_constraints p i) x = a := by
  intro i hi
  obtain ⟨a, b, hab⟩ := LinearCQ_linear_constraint_eq x Lx i hi
  use a; use b; constructor; exact hab
  rw [hab]
  exact ((hasGradientAt_iff_hasFDerivAt.mpr (toDual ℝ _ a).hasFDerivAt).add_const b).gradient

theorem LinearCQ_linear_constraint_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) :
    ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, (inequality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b := by
  intro i hi
  simp only [LinearCQ] at Lx
  obtain Lx := (Lx).2 i hi
  exact (IsLinear_iff' _).mp Lx

theorem LinearCQ_linear_constraint_gradient_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) :
    ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, ((inequality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b) ∧
    gradient (inequality_constraints p i) x = a := by
  intro i hi
  obtain ⟨a, b, hab⟩ := LinearCQ_linear_constraint_ineq x Lx i hi
  use a; use b; constructor; exact hab
  rw [hab]
  exact ((hasGradientAt_iff_hasFDerivAt.mpr (toDual ℝ _ a).hasFDerivAt).add_const b).gradient


theorem first_order_neccessary_general (p1 : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ)
    (loc : EuclideanSpace ℝ (Fin n)) (hl : p1.Local_Minimum loc)
    (hf : Differentiable ℝ p1.objective)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p1 i) loc)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p1 i) loc)
    (h : p1.linearized_feasible_directions loc = legacyPosTangentConeAt p1.FeasSet loc) :
    p1.FeasPoint loc ∧ (∃ (lambda1 : τ → ℝ) (lambda2 : σ → ℝ),
    (gradient (fun m ↦ (p1.Lagrange_function m lambda1 lambda2)) loc = 0) ∧ (∀ j : σ, lambda2 j ≥ 0) ∧
    (∀ j : σ, (lambda2 j) * (p1.inequality_constraints j loc) = 0)) := by
  classical
  refine ⟨hl.1, ?_⟩
  have hnone := local_Minimum_constraint_qualification_descent_direction'' loc hl hf h
  obtain ⟨lam, mu, hmu, hgrad⟩ :=
    (OptlibRecovery.FarkasFinal.Farkas (τ := τ) (σ := σ ∩ p1.active_set loc)
      (a := fun i => gradient (p1.equality_constraints i) loc)
      (b := fun i => gradient (p1.inequality_constraints i) loc)
      (c := gradient p1.objective loc)).mpr hnone
  let mu1 : σ → ℝ := fun i => if hi : i.1 ∈ p1.active_set loc then
    mu ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hi⟩⟩ else 0
  have hsum : ∑ i : σ, mu1 i • gradient (p1.inequality_constraints i) loc =
      ∑ i : (σ ∩ p1.active_set loc : Finset ℕ),
        mu i • gradient (p1.inequality_constraints i) loc := by
    apply subtype_sum σ (p1.active_set loc)
    · intro i
      simp [mu1, (Finset.mem_inter.mp i.2).2]
    · intro i hi
      simp [mu1, hi]
  have he (i : τ) : HasGradientAt (fun y => lam i * p1.equality_constraints i y)
      (lam i • gradient (p1.equality_constraints i) loc) loc := by
    simpa using ((conte i i.2).differentiableAt_one.hasGradientAt.const_mul (lam i))
  have hi (i : σ) : HasGradientAt (fun y => mu1 i * p1.inequality_constraints i y)
      (mu1 i • gradient (p1.inequality_constraints i) loc) loc := by
    simpa using ((conti i i.2).differentiableAt_one.hasGradientAt.const_mul (mu1 i))
  refine ⟨lam, mu1, ?_, ?_, ?_⟩
  · have hg := ((hf loc).hasGradientAt.sub
      (HasGradientAt.sum (u := Finset.univ) (fun i _ => he i))).sub
        (HasGradientAt.sum (u := Finset.univ) (fun i _ => hi i))
    have hzero : gradient p1.objective loc -
        (∑ i : τ, lam i • gradient (p1.equality_constraints i) loc) -
        (∑ i : σ, mu1 i • gradient (p1.inequality_constraints i) loc) = 0 := by
      rw [hsum, hgrad]
      abel
    simpa only [Lagrange_function, hzero] using hg.gradient
  · intro j
    dsimp [mu1]
    split_ifs with hj
    · exact hmu _
    · exact le_rfl
  · intro j
    dsimp [mu1]
    split_ifs with hj
    · have hjnotτ : j.1 ∉ τ := by
        intro hjτ
        have := Finset.mem_inter.mpr ⟨hjτ, j.2⟩
        simpa [p1.eq_ine_not_intersect] using this
      have hz : p1.inequality_constraints j loc = 0 := by
        obtain hτ | hσ := Finset.mem_union.mp hj
        · exact False.elim (hjnotτ hτ)
        · exact (Finset.mem_filter.mp hσ).2
      rw [hz, mul_zero]
    · exact zero_mul _

end OptlibRecovery.Constrained
