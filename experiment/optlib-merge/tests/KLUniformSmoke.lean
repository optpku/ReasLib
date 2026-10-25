import ReasLib
import Mathlib.Analysis.InnerProductSpace.ProdL2
import experiment.«optlib-merge».tests.KLUniformRecovery
noncomputable section
open Set Topology InnerProductSpace
-- Empty sets do not need any KL point or nonempty-distance assumption.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) :
    ∃ ε ∈ Ioi 0, ∃ η ∈ Ioi 0, ∃ φ ∈ OptlibRecovery.KL.desingularizing_function η,
      ∀ u ∈ (∅ : Set E), ∀ x ∈
        {y : E | (Metric.infEDist y ∅).toReal < ε} ∩ {y | f u < f y ∧ f y < f u+η},
        1 ≤ ENNReal.ofReal (deriv φ (f x-f u))*
          Metric.infEDist 0 (OptlibRecovery.Frechet.subdifferential f x) :=
  OptlibRecovery.KL.uniformized_KL_property isCompact_empty (by simp)
    (by simp [OptlibRecovery.KL.is_constant_on])
private abbrev H := WithLp 2 (ℝ × ℝ)
private def normal : H := WithLp.toLp 2 ((1,0) : ℝ × ℝ)
private def lin (p : H) : ℝ := inner ℝ normal p
private def levelPair : Set H := {WithLp.toLp 2 (0,0),WithLp.toLp 2 (0,1)}
-- Two distinct noncritical points on one level set consume the new uniform interface.
example : ∃ ε > 0, ∃ η > 0, ∃ φ, IsKLDesingularizer φ η ∧ ∀ u ∈ levelPair,
    ∀ x ∈ Metric.thickening ε levelPair ∩ {y | lin u < lin y ∧ lin y < lin u+η},
    1 ≤ ENNReal.ofReal (deriv φ (lin x-lin u))*
      Metric.infEDist 0 (innerProductLimitingSubdifferentialAt lin x) := by
  have hc : IsCompact levelPair := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  have hKL (x : H) : HasKLAt lin
      (fun y => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt lin y)) x := by
    apply hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt
    have hs : innerProductLimitingSubdifferentialAt lin x = {normal} :=
      innerProductLimitingSubdifferentialAt_eq_singleton
        (fun y => (toDualMap ℝ H normal).hasFDerivAt) continuous_const.continuousAt
    rw [hs]
    intro h
    have hg := congrArg (fun z : H => (WithLp.ofLp z).1) (mem_singleton_iff.mp h)
    norm_num [normal] at hg
  have hconstant : ∀ u ∈ levelPair, ∀ v ∈ levelPair, lin u = lin v := by
    intro u hu v hv
    simp only [levelPair,mem_insert_iff,mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [lin,normal]
  exact hc.exists_uniform_kl_inequality (fun x hx => hKL x) hconstant
-- Original toReal neighborhoods are transported only after a member proves nonemptiness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x : E) (h : OptlibRecovery.KL.KL_point f x) :
    ∃ ε > 0, ∃ η > 0, ∃ φ ∈ OptlibRecovery.KL.desingularizing_function η,
      ∀ y, (Metric.infEDist y ({x} : Set E)).toReal < ε →
        f x < f y → f y < f x+η →
        1 ≤ ENNReal.ofReal (deriv φ (f y-f x))*
          Metric.infEDist 0 (OptlibRecovery.Frechet.subdifferential f y) := by
  obtain ⟨ε,hε,η,hη,φ,hφ,hall⟩ := OptlibRecovery.KL.uniformized_KL_property
    (isCompact_singleton : IsCompact ({x} : Set E))
    (fun u hu => by simpa only [mem_singleton_iff.mp hu] using h)
    (by intro u hu v hv; simpa only [mem_singleton_iff.mp hu,mem_singleton_iff.mp hv])
  exact ⟨ε,hε,η,hη,φ,hφ,fun y hy hlo hhi => hall x (by simp) y ⟨hy,hlo,hhi⟩⟩
