module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The set-valued projection mapping `P_C` sends `x` to the points of `C` minimizing
`y ↦ ‖y - x‖` over `C`. -/
def projection_mapping (C : Set E) : E → Set E :=
  fun x ↦ {y | y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y}

notation "P[" C "]" => projection_mapping C

-- Proof sketch: unfold `projection_mapping`; membership in `P[C] x` is definitionally the
-- conjunction that `y ∈ C` and that `y` minimizes the distance from `x` over `C`.
/-- A point `y` belongs to `P[C] x` exactly when `y ∈ C` and it minimizes the distance from `x`
over `C`. -/
@[simp]
theorem mem_projection_mapping_iff {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y :=
  Iff.rfl

/-- If the distances from `x` and `x'` induce the same pairwise comparisons on `D`,
then their projection sets onto `D` agree. -/
theorem projection_mapping_eq_of_pairwise_norm_comparison
    (D : Set E) (x x' : E)
    (hcmp : ∀ {y z : E}, y ∈ D → z ∈ D →
      (‖y - x‖ ≤ ‖z - x‖ ↔ ‖y - x'‖ ≤ ‖z - x'‖)) :
    P[D] x = P[D] x' := by
  ext y
  rw [mem_projection_mapping_iff, mem_projection_mapping_iff]
  constructor
  · rintro ⟨hyD, hyMin⟩
    refine ⟨hyD, ?_⟩
    rw [isMinOn_iff] at hyMin ⊢
    intro z hz
    exact (hcmp hyD hz).mp (hyMin z hz)
  · rintro ⟨hyD, hyMin⟩
    refine ⟨hyD, ?_⟩
    rw [isMinOn_iff] at hyMin ⊢
    intro z hz
    exact (hcmp hyD hz).mpr (hyMin z hz)

/-- Every point in the projection set `P[C] x` belongs to `C`. -/
theorem mem_of_mem_projection_mapping {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    y ∈ C :=
  (mem_projection_mapping_iff.mp hy).1

/-- Any point in `P[C] x` realizes the infimum distance from `x` to `C`. -/
theorem norm_eq_iInf_of_mem_projection_mapping {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    ‖x - y‖ = ⨅ z : C, ‖x - z‖ := by
  have hyC : y ∈ C := mem_of_mem_projection_mapping hy
  have hyMin : IsMinOn (fun z ↦ ‖z - x‖) C y := (mem_projection_mapping_iff.mp hy).2
  simpa [norm_sub_rev] using (IsMinOn.iInf_eq hyC hyMin).symm

/-- If `x` has a projection onto `C` and every such projection point already lies in `D`, then
restricting `C` to `D ∩ C` does not change the projection set. -/
theorem projection_mapping_inter_eq_of_projection_mapping_subset
    (C D : Set E) (x : E)
    (hproj_nonempty : (P[C] x).Nonempty)
    (hproj_subset : P[C] x ⊆ D) :
    P[D ∩ C] x = P[C] x := by
  rcases hproj_nonempty with ⟨p, hp_proj_mem⟩
  have hpD : p ∈ D := hproj_subset hp_proj_mem
  rw [mem_projection_mapping_iff] at hp_proj_mem
  have hp_inter : p ∈ P[D ∩ C] x := by
    rw [mem_projection_mapping_iff]
    refine ⟨⟨hpD, hp_proj_mem.1⟩, ?_⟩
    simpa [Set.inter_comm] using hp_proj_mem.2.inter D
  ext y
  constructor
  · intro hy
    have hyC : y ∈ C := (mem_of_mem_projection_mapping hy).2
    have hy_eq : ‖x - y‖ = ‖x - p‖ := by
      rw [norm_eq_iInf_of_mem_projection_mapping hy]
      rw [norm_eq_iInf_of_mem_projection_mapping hp_inter]
    rw [mem_projection_mapping_iff, isMinOn_iff]
    refine ⟨hyC, ?_⟩
    intro z hz
    have hp_le : ‖p - x‖ ≤ ‖z - x‖ := by
      simpa [norm_sub_rev] using (isMinOn_iff.mp hp_proj_mem.2) z hz
    simpa [norm_sub_rev, hy_eq] using hp_le
  · intro hy
    rw [mem_projection_mapping_iff] at hy ⊢
    refine ⟨⟨hproj_subset ?_, hy.1⟩, ?_⟩
    · exact hy
    · rw [isMinOn_iff] at hy ⊢
      intro z hz
      exact hy.2 z hz.2

/-- In a proper normed additive group, every nonempty closed set has a nonempty projection set. -/
theorem projection_mapping_nonempty_of_nonempty_isClosed [ProperSpace E]
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (x : E) :
    (P[C] x).Nonempty := by
  obtain ⟨y, hyC, hyinf⟩ := hC_closed.exists_infDist_eq_dist hC_nonempty x
  refine ⟨y, ?_⟩
  rw [mem_projection_mapping_iff, isMinOn_iff]
  refine ⟨hyC, ?_⟩
  intro z hz
  have hz' : Metric.infDist x C ≤ dist x z := Metric.infDist_le_dist_of_mem hz
  simpa [dist_eq_norm, dist_comm, hyinf, norm_sub_rev] using hz'
