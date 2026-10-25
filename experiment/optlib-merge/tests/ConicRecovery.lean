import ReasLib.Geometry.Convex.Cone.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Finset Set
namespace OptlibRecovery.Conic
variable {n:ℕ} {x:EuclideanSpace ℝ (Fin n)}
def quadrant : Set (ℕ→ℝ) := {t | ∀i,0≤t i}
def coe (s:Finset ℕ) : s→ℕ := fun i=>i
def cone (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun t=>∑i∈s,t i • V i) '' quadrant
lemma quadrant_eq_Ici : quadrant=Ici (0:ℕ→ℝ) := rfl
lemma coe_eq_val (s:Finset ℕ) : coe s=Subtype.val := rfl
lemma cone_eq_hull (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) :
    cone s V=PointedCone.hull ℝ (V '' (s:Set ℕ)) := by
  ext y
  change y∈cone s V ↔ y∈Submodule.span {r:ℝ // 0≤r} (V '' (s:Set ℕ))
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩:{r:ℝ // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:ℝ),fun i=>(c i).property,rfl⟩

private lemma mem_conic_erase (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n))
    (nidp:¬LinearIndependent ℝ (V ∘ coe s)) (hx:x∈cone s V) :
    ∃y:s,x∈cone (s.erase y) V := by
  have hcan : x∈PointedCone.hull ℝ (V '' (s:Set ℕ)) := by simpa only [cone_eq_hull] using hx
  obtain ⟨τ,hτ,hxτ,hind,hmin⟩ := PointedCone.exists_minimal_linearIndependent s V hcan
  have hne : τ≠s := by
    intro heq
    subst τ
    apply nidp
    simpa only [Function.comp_def,coe] using hind
  have hnot : ¬s⊆τ := fun hs=>hne (Finset.Subset.antisymm hτ hs)
  obtain ⟨y,hys,hyτ⟩ := Finset.not_subset.mp hnot
  refine ⟨⟨y,hys⟩,?_⟩
  rw [cone_eq_hull]
  have hsub : (τ:Set ℕ)⊆(s.erase y:Set ℕ) := Finset.subset_erase.mpr ⟨hτ,hyτ⟩
  exact Submodule.span_mono (Set.image_mono hsub) hxτ

theorem conic_Caratheodory (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) :
    ∀x∈cone s V,∃τ:Finset ℕ,τ⊆s ∧ x∈cone τ V ∧ LinearIndependent ℝ (V ∘ coe τ) ∧
      ∀σ:Finset ℕ,σ⊆s→x∈cone σ V→τ.card≤σ.card := by
  intro x hx
  have hcan : x∈PointedCone.hull ℝ (V '' (s:Set ℕ)) := by simpa only [cone_eq_hull] using hx
  obtain ⟨τ,hτ,hxτ,hind,hmin⟩ := PointedCone.exists_minimal_linearIndependent s V hcan
  refine ⟨τ,hτ,?_,?_,?_⟩
  · rwa [cone_eq_hull]
  · simpa only [Function.comp_def,coe] using hind
  · intro σ hs hx
    apply hmin σ hs
    simpa only [cone_eq_hull] using hx
end OptlibRecovery.Conic
