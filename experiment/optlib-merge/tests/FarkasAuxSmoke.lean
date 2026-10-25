import ReasLib
import experiment.«optlib-merge».tests.FarkasAuxRecovery
noncomputable section
open Set Finset

-- The source coefficient representation includes an empty index family.
example {n:ℕ} (b:ℕ→EuclideanSpace ℝ (Fin n)) :
    {z | ∃mu:(∅:Finset ℕ)→ℝ,(∀i,0≤mu i) ∧ z=∑i,mu i • b i}=
      OptlibRecovery.Conic.cone ∅ b :=
  OptlibRecovery.FarkasAux.polyhedra_iff_cone b

-- Mixed imports transport nonnegative coefficients, including zero coefficients, to the public hull.
example {n:ℕ} (s:Finset ℕ) (b:ℕ→EuclideanSpace ℝ (Fin n))
    (mu:s→ℝ) (hm:∀i,0≤mu i) (x:EuclideanSpace ℝ (Fin n))
    (hx:x=∑i,mu i • b i) : x∈PointedCone.hull ℝ (b '' (s:Set ℕ)) := by
  have hc : x∈OptlibRecovery.Conic.cone s b := by
    rw [←OptlibRecovery.FarkasAux.polyhedra_iff_cone b]
    exact ⟨mu,hm,hx⟩
  simpa only [OptlibRecovery.Conic.cone_eq_hull] using hc
