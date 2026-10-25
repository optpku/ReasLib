/-
Copyright (c) 2024 Shengyang Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengyang Xu
-/
import ReasLib.Geometry.Convex.Cone.Closed
import experiment.«optlib-merge».tests.ConicRecovery
noncomputable section
open Set Finset
namespace OptlibRecovery.ClosedCone
open OptlibRecovery.Conic
variable {n:ℕ}
def quadrant' (s:Finset ℕ) : Set (s→ℝ) := {t | ∀i,0≤t i}
def cone' (s:Finset ℕ) (V:s→EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun t=>∑i,t i • V i) '' quadrant' s
lemma quadrant'_eq_Ici (s:Finset ℕ) : quadrant' s=Ici (0:s→ℝ) := rfl
lemma cone'_eq_hull (s:Finset ℕ) (V:s→EuclideanSpace ℝ (Fin n)) :
    cone' s V=(PointedCone.hull ℝ (Set.range V):Set (EuclideanSpace ℝ (Fin n))) := by
  ext y
  change y∈cone' s V ↔ y∈Submodule.span {r:ℝ // 0≤r} (Set.range V)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩:{r:ℝ // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:ℝ),fun i=>(c i).property,rfl⟩

lemma cone_trans (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) :
    cone' s (V ∘ coe s)=cone s V := by
  simp only [cone'_eq_hull,cone_eq_hull,Set.image_eq_range,Function.comp_def,coe]
  rfl

lemma cone_subset_of_idx_subset' (s τ:Finset ℕ) (hsub:τ⊆s)
    (V:ℕ→EuclideanSpace ℝ (Fin n)) : cone τ V⊆cone s V := by
  rw [cone_eq_hull,cone_eq_hull]
  exact Submodule.span_mono (Set.image_mono hsub)

lemma cone_eq_finite_union (s : Finset ℕ) (V : ℕ → (EuclideanSpace ℝ (Fin n))):
    ∃ F : Finset (Set (EuclideanSpace ℝ (Fin n))),
    (cone s V = ⋃ C ∈ F, C) ∧
    (∀ C ∈ F, ∃ τ : Finset ℕ, C = cone τ V ∧ (LinearIndependent ℝ (V ∘ coe τ))) := by
  classical
  let idx_set := {τ : Finset ℕ | (τ ⊆ s) ∧ (LinearIndependent ℝ (V ∘ coe τ))}
  have finite_idx : idx_set.Finite := by
    have finite_ps : Finite s.powerset := by apply Finset.finite_toSet
    have idx_sub_ps : idx_set ⊆ s.powerset := by
      intro τ τin
      simp [idx_set] at τin
      apply Finset.mem_powerset.2 τin.1
    apply Set.Finite.subset _ idx_sub_ps
    apply finite_ps
  let idx_to_cone := fun τ : Finset ℕ ↦ cone τ V
  let F := idx_to_cone '' idx_set
  have finite_F : F.Finite := by apply Set.Finite.image; apply finite_idx
  use Set.Finite.toFinset finite_F
  constructor
  · ext x; constructor
    · intro xin
      let mem_x := conic_Caratheodory s V x xin
      rcases mem_x with ⟨τ, τsubs, xinτ, idpτ, _⟩
      simp [F, idx_set, idx_to_cone]
      use τ
    · simp [F, idx_set, idx_to_cone]
      intro τ τsubs _ xinτ
      apply cone_subset_of_idx_subset' s τ τsubs V xinτ
  · intro C Cin
    simp [F] at Cin; rcases Cin with ⟨τ, τin, Ceq⟩
    use τ; constructor
    · rw [← Ceq]
    · simp [idx_set] at τin; exact τin.2


-- The stronger public theorem no longer needs this original source assumption.
set_option linter.unusedVariables false in
lemma closed_conic_idp (s:Finset ℕ) (V:s→EuclideanSpace ℝ (Fin n))
    (idp:LinearIndependent ℝ V) : IsClosed (cone' s V) := by
  clear idp
  rw [cone'_eq_hull]
  simpa only [Finset.coe_univ,Set.image_univ] using
    PointedCone.isClosed_hull_finset_image (Finset.univ:Finset s) V

theorem closed_conic (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) : IsClosed (cone s V) := by
  rw [cone_eq_hull]
  exact PointedCone.isClosed_hull_finset_image s V
end OptlibRecovery.ClosedCone
