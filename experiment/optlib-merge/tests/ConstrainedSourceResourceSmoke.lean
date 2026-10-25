import «experiment».«optlib-merge».tests.ConstrainedSourceResources

noncomputable section
open Filter
open scoped Topology

-- Empty Euclidean dimension and an independent natural scale remain accepted.
example {y z : EuclideanSpace ℝ (Fin 0)} {k : ℕ} (h : ‖(k : ℝ) • y‖ ≠ 0) :
    (1 / ‖y‖) • (y - (1 / (k : ℝ)) • z) =
      (1 / ‖(k : ℝ) • y‖) • ((k : ℝ) • y - z) :=
  OptlibRecovery.Constrained.eq_lemma h

-- The inverse-neighborhood conclusion applies to an arbitrary nonzero vector.
example {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (s : Set (EuclideanSpace ℝ (Fin n)))
    (hs : s ∈ 𝓝 v) :
    s ∈ comap (fun z : EuclideanSpace ℝ (Fin n) ↦
      if ‖z‖ = 0 then v else ‖z‖⁻¹ • (z - v)) (𝓝 0) :=
  OptlibRecovery.Constrained.comap2 hv hs
