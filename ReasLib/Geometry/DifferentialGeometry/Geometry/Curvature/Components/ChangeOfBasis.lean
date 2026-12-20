/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Components.Basic

/-! # Change of frame and contractions of covariant tensor components -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

variable {σ ι κ μ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]

/-- Components in a new frame whose columns in the old frame are `P`. -/
def pullbackComponents (P : ι → κ → ℝ) (A : (σ → ι) → ℝ) (i : σ → κ) : ℝ :=
  ∑ j, (∏ s, P (j s) (i s)) * A j

theorem pullbackComponents_comp (P : ι → κ → ℝ) (Q : κ → μ → ℝ)
    (A : (σ → ι) → ℝ) :
    pullbackComponents Q (pullbackComponents P A) =
      pullbackComponents (fun i k => ∑ j, P i j * Q j k) A := by
  classical
  funext x
  simp only [pullbackComponents, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm, mul_assoc]

@[simp]
theorem pullbackComponents_id [DecidableEq ι] (A : (σ → ι) → ℝ) :
    pullbackComponents (fun i j : ι => if i = j then 1 else 0) A = A := by
  classical
  funext i
  unfold pullbackComponents
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hji
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs), zero_mul]
  · simp

omit [Fintype κ] in
theorem pullbackComponents_slots2 (P : ι → κ → ℝ) (A : (Fin 2 → ι) → ℝ)
    (a b : κ) :
    pullbackComponents P A (slots2 a b) = ∑ i, ∑ j, P i a * P j b * A (slots2 i j) := by
  rw [pullbackComponents, Fintype.sum_fin_two]
  have h (i j : ι) : ![i, j] = slots2 i j := by
    funext p
    fin_cases p <;> rfl
  simp only [h, Fin.prod_univ_two, slots2, Fin.isValue, Fin.reduceEq, ↓reduceIte]

omit [Fintype κ] in
theorem pullbackComponents_slots4 (P : ι → κ → ℝ) (A : (Fin 4 → ι) → ℝ)
    (a b c d : κ) :
    pullbackComponents P A (slots4 a b c d) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        P i a * P j b * P k c * P l d * A (slots4 i j k l) := by
  rw [pullbackComponents, sum_slots4]
  simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, ↓reduceIte]

omit [Fintype κ] in
/-- Relabeling the slots can be done in either frame. -/
theorem pullbackComponents_permute (P : ι → κ → ℝ) (A : (σ → ι) → ℝ)
    (i : σ → κ) (e : Equiv.Perm σ) :
    pullbackComponents P A (i ∘ e) =
      pullbackComponents P (fun J => A (J ∘ e)) i := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ ?_
  intro J
  change (∏ s, P (J s) (i s)) * A (J ∘ e) =
    (∏ s, P (J (e s)) (i (e s))) * A (J ∘ e)
  rw [Equiv.prod_comp e (fun s => P (J s) (i s))]

section Evaluation

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

omit [Fintype κ] in
/-- Evaluation of a multilinear map after changing all its arguments by the
same matrix. The original family need not be a basis. -/
theorem pullbackComponents_apply (P : ι → κ → ℝ) (v : ι → V)
    (A : ContinuousMultilinearMap ℝ (fun _ : σ => V) ℝ) (i : σ → κ) :
    A (fun s => ∑ j, P j (i s) • v j) =
      pullbackComponents P (fun j => A (v ∘ j)) i := by
  classical
  rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

omit [Fintype κ] in
/-- A frame whose coordinates in a basis are known can be evaluated by
pulling back just the array of components in that basis. -/
theorem pullbackComponents_of_basis (P : ι → κ → ℝ)
    (b : Module.Basis ι ℝ V) (e : κ → V)
    (hP : ∀ i j, P j i = b.repr (e i) j)
    (A : ContinuousMultilinearMap ℝ (fun _ : σ => V) ℝ) (i : σ → κ) :
    A (e ∘ i) = pullbackComponents P (fun j => A (b ∘ j)) i := by
  rw [← pullbackComponents_apply]
  congr 1
  funext s
  simp only [Function.comp_apply, hP, b.sum_repr]

end Evaluation

variable (P : ι → κ → ℝ) (g : κ → κ → ℝ) [DecidableEq ι]
  (hg : ∀ a b, ∑ i, ∑ j, P a i * g i j * P b j = if a = b then 1 else 0)

include hg in
/-- Raising and contracting one pair of transformed covectors in an
orthonormal frame. The inverse metric is given in the new frame. -/
theorem contract_pullbackComponents (v w : ι → ℝ) :
    ∑ i, ∑ j, g i j * (∑ a, P a i * v a) * (∑ b, P b j * w b) = ∑ a, v a * w a := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Fintype.sum_comm_blocks, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ b, (∑ i, ∑ j, P a i * g i j * P b j) * (v a * w b) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by simp [hg]

omit [DecidableEq ι] [Fintype κ] in
private theorem pullbackComponents_pair (A : (Fin 4 → ι) → ℝ) (a b i k : κ) :
    pullbackComponents P A (slots4 a i b k) =
      ∑ y, P y k * ∑ x, P x i *
        ∑ u, ∑ v, P u a * P v b * A (slots4 u x v y) := by
  rw [pullbackComponents_slots4]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
  ring

include hg in
private theorem contract_pair (U V : ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j * g k l *
      (∑ y, P y k * ∑ x, P x i * U x y) * (∑ y, P y l * ∑ x, P x j * V x y) =
    ∑ y, ∑ x, U x y * V x y := by
  calc
    _ = ∑ i, ∑ j, g i j * ∑ y, (∑ x, P x i * U x y) * (∑ x, P x j * V x y) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← contract_pullbackComponents P g hg (fun y => ∑ x, P x i * U x y)
        (fun y => ∑ x, P x j * V x y)]
      simp only [Finset.mul_sum _ _ (g i j), ← mul_assoc]
    _ = _ := by
      simp_rw [Finset.mul_sum _ _ (g _ _)]
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simpa only [mul_assoc] using contract_pullbackComponents P g hg
        (fun x => U x y) (fun x => V x y)

include hg in
/-- Contraction of two covariant four-tensors along the second and fourth
slots commutes with change of frame. The output slots are grouped by tensor. -/
theorem contract_pullbackComponents_four (A B : (Fin 4 → ι) → ℝ) (a b c d : κ) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j * g k l *
      pullbackComponents P A (slots4 a i b k) *
      pullbackComponents P B (slots4 c j d l) =
    pullbackComponents P (fun J => ∑ x, ∑ y,
      A (slots4 (J 0) x (J 1) y) * B (slots4 (J 2) x (J 3) y)) (slots4 a b c d) := by
  conv_lhs => simp only [pullbackComponents_pair]
  rw [contract_pair P g hg
    (fun x y => ∑ u, ∑ v, P u a * P v b * A (slots4 u x v y))
    (fun x y => ∑ u, ∑ v, P u c * P v d * B (slots4 u x v y))]
  rw [pullbackComponents]
  conv_rhs => simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_slots4]
  conv_lhs => simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  ring

include hg in
/-- Apply a covariant bilinear form with one raised index to a specified slot.
After transforming both tensors, the inverse metric contracts the new indices. -/
theorem contract_pullbackComponents_update
    (B : ι → ι → ℝ) (A : (σ → ι) → ℝ) (v : σ → κ) (s : σ) :
    ∑ p, ∑ q, g p q * (∑ i, ∑ j, P i (v s) * P j q * B i j) *
        pullbackComponents P A (Function.update v s p) =
      pullbackComponents P (fun J => ∑ a, B (J s) a * A (Function.update J s a)) v := by
  let W (J : σ → ι) := ∏ r ∈ Finset.univ.erase s, P (J r) (v r)
  let F (a : ι) := ∑ J : σ → ι, if J s = a then W J * A J else 0
  let H (a : ι) := ∑ i, P i (v s) * B i a
  have hp (p : κ) : pullbackComponents P A (Function.update v s p) = ∑ a, P a p * F a := by
    dsimp only [F, pullbackComponents]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    have hprod : (∏ r ∈ Finset.univ.erase s, P (J r) (Function.update v s p r)) = W J :=
      Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
    simp [hprod, mul_ite, mul_assoc]
  have hq (q : κ) : (∑ i, ∑ j, P i (v s) * P j q * B i j) = ∑ a, P a q * H a := by
    rw [Finset.sum_comm]
    simp only [H, Finset.mul_sum, mul_assoc, mul_left_comm]
  simp_rw [hp, hq, mul_right_comm (g _ _) (∑ a, P a _ * H a)]
  rw [contract_pullbackComponents P g hg F H]
  let τ (p : (σ → ι) × ι) := (Function.update p.1 s p.2, p.1 s)
  have ht : Function.Involutive τ := by
    intro p
    simp [τ]
  have hswap (U : (σ → ι) → ι → ℝ) :
      ∑ J, ∑ a, U J a = ∑ J, ∑ a, U (Function.update J s a) (J s) := by
    simpa only [Fintype.sum_prod_type, Function.Involutive.toPerm, Equiv.coe_fn_mk, τ] using
      (Equiv.sum_comp (ht.toPerm τ) (fun p => U p.1 p.2)).symm
  unfold pullbackComponents F
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [hswap]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Function.update_self, Function.update_idem, Function.update_eq_self]
  unfold H
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
  have ha : (∏ r ∈ Finset.univ.erase s, P (Function.update J s a r) (v r)) = W J :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  rw [ha]
  ring

end DifferentialGeometry.Geometry.Curvature
