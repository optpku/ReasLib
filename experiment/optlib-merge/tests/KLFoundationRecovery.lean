import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
import experiment.«optlib-merge».tests.FrechetBasicRecovery
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Set.Subsingleton
/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.KL
open OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def limsubdifferential_Graph (f : E → ℝ) :=
  {(x,fx,u) : E × ℝ × E | fx = f x ∧ u ∈ f_subdifferential f x}
def subdifferential_Graph (f : E → ℝ) :=
  {(x,u) : E × E | u ∈ subdifferential f x}
lemma subdifferential_Graph' (f : E → ℝ) :
    subdifferential_Graph f =
      {(x,u) : E × E | (x,f x,u) ∈ closure (limsubdifferential_Graph f)} := by
  ext p
  simpa only [subdifferential_Graph,limsubdifferential_Graph,mem_setOf_eq,
    subdifferential_eq,f_subdifferential_eq] using
    (mem_innerProductLimitingSubdifferentialAt_iff_mem_closure (f := f) (x := p.1) (v := p.2))
theorem GraphOfSubgradientIsClosed {f : E → ℝ} {xn un : ℕ → E} {x u : E}
    (hx : ∀ n, (xn n,un n) ∈ subdifferential_Graph f)
    (hconv : Tendsto (fun n => (xn n,un n)) atTop (𝓝 (x,u)))
    (hf : Tendsto (fun n => f (xn n)) atTop (𝓝 (f x))) :
    (x,u) ∈ subdifferential_Graph f := by
  rw [subdifferential_Graph',mem_setOf_eq]
  apply isClosed_closure.mem_of_tendsto
    (hconv.fst_nhds.prodMk_nhds (hf.prodMk_nhds hconv.snd_nhds))
  exact Eventually.of_forall fun n => by
    simpa only [subdifferential_Graph',mem_setOf_eq] using hx n
end OptlibRecovery.KL
/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
noncomputable section
open Set
namespace OptlibRecovery.KL
lemma deriv_of_const_mul_func (c : ℝ) (x : ℝ) : deriv (fun t : ℝ => c⁻¹*t) x = c⁻¹ :=
  deriv_const_mul_id _
lemma one_div_type_trans : ∀ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ)+1)) = 1 / ((n : ENNReal)+1) := by
  intro n
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_add_one_pos n),
    ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num)]
  simp
lemma const_mul_edist_ge_one {c : ℝ} {ed : ENNReal} (hpos : c > 0)
    (hed : ed ≥ ENNReal.ofReal c) : ENNReal.ofReal c⁻¹*ed ≥ ENNReal.ofReal 1 := by
  have heq : ENNReal.ofReal c⁻¹*ENNReal.ofReal c = ENNReal.ofReal 1 := by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
  rw [←heq]
  exact mul_le_mul' le_rfl hed
lemma real_geq_ennreal_ofreal_geq {a b : ℝ} {c : ENNReal} (hgeq : a ≥ b) (apos : a > 0) :
    ENNReal.ofReal a*c ≥ ENNReal.ofReal b*c :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal hgeq) le_rfl
-- Keep the original data predicate; no duplicate public library definition.
def is_constant_on {E : Type*} (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y
lemma exist_constant_value {E : Type*} (f : E → ℝ) {Ω : Set E} (h : is_constant_on f Ω)
    (h_nonempty : Ω.Nonempty) : ∃ μ : ℝ, ∀ x ∈ Ω, f x = μ := by
  have hi : (f '' Ω).Subsingleton := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h x hx y hy
  obtain ⟨μ,hm⟩ := Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨h_nonempty.image f,hi⟩
  exact ⟨μ,fun x hx => Set.mem_singleton_iff.mp (hm ▸ Set.mem_image_of_mem f hx)⟩
end OptlibRecovery.KL
