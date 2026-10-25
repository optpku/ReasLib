import ReasLib.Geometry.Convex.Cone.Caratheodory
import experiment.«optlib-merge».tests.ConicRecovery
noncomputable section
open Set Finset

-- Empty generators still contain zero; no nonempty-generator assumption is present.
example {ι E:Type*} [AddCommGroup E] [Module ℝ E] (V:ι→E) :
    ∃τ:Finset ι,τ=∅ ∧ LinearIndependent ℝ (fun i:τ=>V i) := by
  obtain ⟨τ,ht,hx,hi,hmin⟩ := PointedCone.exists_minimal_linearIndependent (x:=(0:E)) (∅:Finset ι) V
    (show (0:E)∈PointedCone.hull ℝ (V '' ((∅:Finset ι):Set ι)) from Submodule.zero_mem _)
  exact ⟨τ,by simpa using ht,hi⟩

-- Repeated generator labels in an arbitrary real module need no injectivity or topology.
example {E:Type*} [AddCommGroup E] [Module ℝ E] (v:E) :
    ∃τ:Finset ℕ,τ⊆{0,1} ∧ v∈PointedCone.hull ℝ ((fun _:ℕ=>v) '' (τ:Set ℕ)) ∧
      LinearIndependent ℝ (fun _:τ=>v) ∧ τ.card≤1 := by
  have hp : v∈PointedCone.hull ℝ ((fun _:ℕ=>v) '' (({0,1}:Finset ℕ):Set ℕ)) :=
    PointedCone.subset_hull ⟨0,by simp,rfl⟩
  have hs : v∈PointedCone.hull ℝ ((fun _:ℕ=>v) '' (({0}:Finset ℕ):Set ℕ)) :=
    PointedCone.subset_hull ⟨0,by simp,rfl⟩
  obtain ⟨τ,ht,hx,hi,hmin⟩ := PointedCone.exists_minimal_linearIndependent (x:=v) {0,1} (fun _:ℕ=>v) hp
  exact ⟨τ,ht,hx,hi,by simpa using hmin {0} (by simp) hs⟩

-- Zero generators select the empty support by the actual minimum-cardinality guarantee.
example {E:Type*} [AddCommGroup E] [Module ℝ E] (s:Finset ℕ) :
    ∃τ:Finset ℕ,τ=∅ ∧ LinearIndependent ℝ (fun _:τ=>(0:E)) := by
  obtain ⟨τ,ht,hx,hi,hmin⟩ := PointedCone.exists_minimal_linearIndependent (x:=(0:E)) s (fun _:ℕ=>(0:E))
    (show (0:E)∈PointedCone.hull ℝ ((fun _:ℕ=>(0:E)) '' (s:Set ℕ)) from Submodule.zero_mem _)
  have hc := hmin ∅ (by simp) (Submodule.zero_mem _)
  refine ⟨τ,?_,hi⟩
  exact Finset.card_eq_zero.mp (by simpa using hc)

-- The original Euclidean source also includes zero dimension, with empty optimal support.
example (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin 0)) {x:EuclideanSpace ℝ (Fin 0)}
    (hx:x∈OptlibRecovery.Conic.cone s V) :
    ∃τ:Finset ℕ,τ⊆s ∧ x∈OptlibRecovery.Conic.cone τ V ∧ τ.card=0 := by
  obtain ⟨τ,ht,hxτ,hi,hmin⟩ := OptlibRecovery.Conic.conic_Caratheodory s V x hx
  have h0 : x∈OptlibRecovery.Conic.cone ∅ V := by
    have hx0 : x=0 := Subsingleton.elim _ _
    rw [hx0,OptlibRecovery.Conic.cone_eq_hull]
    exact Submodule.zero_mem _
  exact ⟨τ,ht,hxτ,by simpa using hmin ∅ (by simp) h0⟩
