import ReasLib.Geometry.Convex.Cone.Closed
import experiment.«optlib-merge».tests.ClosedConeRecovery
noncomputable section
open Set Finset

-- Infinite-dimensional product-topology ambient spaces need no ambient norm or finite dimension.
example (s:Finset ℕ) (V:ℕ→(ℕ→ℝ)) :
    IsClosed (PointedCone.hull ℝ (V '' (s:Set ℕ)):Set (ℕ→ℝ)) :=
  PointedCone.isClosed_hull_finset_image s V

-- The empty generator family is retained and generates the closed zero cone.
example {E:Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] :
    IsClosed (PointedCone.hull ℝ (∅:Set E):Set E) := by
  simpa only [Finset.coe_empty,Set.image_empty] using
    PointedCone.isClosed_hull_finset_image (∅:Finset Unit) (fun _=>(0:E))

-- A zero generator, including a duplicated zero when v=0, requires no independence hypothesis.
example {E:Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (v:E) :
    IsClosed (PointedCone.hull ℝ ({0,v}:Set E):Set E) := by
  classical
  simpa using PointedCone.isClosed_hull_finset_image ({0,v}:Finset E) id

-- The restored finite-family source statement supplies a closed-set family consumer.
example {n:ℕ} (s:Finset ℕ) (V:ℕ→EuclideanSpace ℝ (Fin n)) :
    ∃F:Finset (Set (EuclideanSpace ℝ (Fin n))),
      OptlibRecovery.Conic.cone s V=⋃C∈F,C ∧ ∀C∈F,IsClosed C := by
  obtain ⟨F,hF,hprop⟩ := OptlibRecovery.ClosedCone.cone_eq_finite_union s V
  refine ⟨F,hF,?_⟩
  intro C hC
  obtain ⟨τ,rfl,_hi⟩ := hprop C hC
  exact OptlibRecovery.ClosedCone.closed_conic τ V
