/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Rayleigh
public import ReasLib.Analysis.Matrix.SymmetricPart
public import ReasLib.Topology.MetricSpace.InfDist

/-! # Trace constraints depending on the least eigenvalue -/

@[expose] public noncomputable section

namespace Matrix

open Set Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace T]

/-- Real symmetric matrices whose trace is bounded below in terms of
their least eigenvalue. -/
def traceRegion (b : ℝ → ℝ) : Set (Matrix ι ι ℝ) :=
  {A | A.IsHermitian ∧ b A.rayleighInf ≤ A.trace}

theorem isClosed_traceRegion {b : ℝ → ℝ} (hb : Continuous b) :
    IsClosed (traceRegion (ι := ι) b) :=
  (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_le (hb.comp continuous_rayleighInf) continuous_id.matrix_trace)

theorem mem_traceRegion_orthogonal_conj_iff [Nonempty ι]
    {A O : Matrix ι ι ℝ} (h : O * Oᵀ = 1) {b : ℝ → ℝ} :
    Oᵀ * A * O ∈ traceRegion b ↔ A ∈ traceRegion b := by
  have hm {X U : Matrix ι ι ℝ} (hu : U * Uᵀ = 1) (hx : X ∈ traceRegion b) :
      Uᵀ * X * U ∈ traceRegion b := by
    have hy : (Uᵀ * X * U).IsHermitian := by
      simpa using isHermitian_conjTranspose_mul_mul U hx.1
    refine ⟨hy, ?_⟩
    rw [trace_conj_of_mul_eq_one hu, hy.rayleighInf_eq_of_charpoly_eq hx.1
      (charpoly_conj_of_mul_eq_one hu)]
    exact hx.2
  refine ⟨fun hx => ?_, hm h⟩
  have hu : Oᵀ * Oᵀᵀ = 1 := by simpa using mul_eq_one_comm.mp h
  simpa only [transpose_transpose, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.mul_assoc A O Oᵀ, Matrix.mul_one] using hm hu hx

/-- A continuous choice through each point, obtained by repairing a possible
trace deficit along a positive direction of constant least eigenvalue. -/
theorem exists_continuousOn_mem_traceRegion [Nontrivial ι]
    {s : Set T} {B : T → ℝ → ℝ} (hB : ∀ x, ContinuousOn (fun t => B t x) s)
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ f : T → Matrix ι ι ℝ, ContinuousOn f s ∧
      ∀ t, f t ∈ traceRegion (B t) ∧ (A ∈ traceRegion (B t) → f t = A) := by
  obtain ⟨P, hP, htr, hp⟩ := hA.exists_posSemidef_trace_one_rayleighInf_add_smul
  let c (t) := max (B t A.rayleighInf - A.trace) 0
  have hc : ContinuousOn c s := ((hB _).sub continuousOn_const).sup continuousOn_const
  refine ⟨fun t => A + c t • P, continuousOn_const.add (hc.smul continuousOn_const), ?_⟩
  intro t
  have ht : 0 ≤ c t := le_max_right _ _
  refine ⟨⟨hA.add (hP.isHermitian.smul (show IsSelfAdjoint (c t) from by
    simp [IsSelfAdjoint])), ?_⟩, fun h => ?_⟩
  · rw [hp _ ht, trace_add, trace_smul, htr, smul_eq_mul, mul_one, add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  · simp [c, max_eq_right (sub_nonpos.mpr h.2)]

theorem nonempty_traceRegion [Nontrivial ι] (b : ℝ → ℝ) :
    (traceRegion (ι := ι) b).Nonempty := by
  obtain ⟨f, _, h⟩ := exists_continuousOn_mem_traceRegion (s := (Set.univ : Set Unit))
    (B := fun _ => b) (fun _ => continuousOn_const) (0 : Matrix ι ι ℝ) isHermitian_zero
  exact ⟨f (), (h ()).1⟩

theorem continuousOn_infDist_traceRegion [Nontrivial ι] {s : Set T} (hs : IsClosed s)
    {B : T → ℝ → ℝ} (hB : ContinuousOn (Function.uncurry B) (s ×ˢ Set.univ)) :
    ContinuousOn (fun p : T × Matrix ι ι ℝ => Metric.infDist p.2 (traceRegion (B p.1)))
      (s ×ˢ Set.univ) := by
  have hslice (x) : ContinuousOn (fun t => B t x) s :=
    hB.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, trivial⟩)
  have hl : LowerHemicontinuousOn (fun t => traceRegion (ι := ι) (B t)) s := by
    intro t ht
    refine lowerHemicontinuousWithinAt_iff.mpr ?_
    rintro u hu ⟨A, hA, ha⟩
    obtain ⟨f,hf,h⟩ := exists_continuousOn_mem_traceRegion hslice A hA.1
    have hft : f t ∈ u := (h t).2 hA ▸ ha
    exact ((hf t ht).eventually (hu.eventually_mem hft)).mono fun v hv =>
      ⟨f v, (h v).1, hv⟩
  apply hl.continuousOn_infDist
  · obtain ⟨f,_,h⟩ := exists_continuousOn_mem_traceRegion hslice
      (0 : Matrix ι ι ℝ) isHermitian_zero
    exact fun t _ => ⟨f t, (h t).1⟩
  · have hclosed : IsClosed {p : T × Matrix ι ι ℝ | p.1 ∈ s ∧ p.2.IsHermitian} :=
      (hs.preimage continuous_fst).inter
        (isClosed_eq continuous_snd.matrix_conjTranspose continuous_snd)
    have hcont : ContinuousOn (fun p : T × Matrix ι ι ℝ => B p.1 p.2.rayleighInf)
        {p | p.1 ∈ s ∧ p.2.IsHermitian} :=
      hB.comp (continuous_fst.prodMk (continuous_rayleighInf.comp continuous_snd)).continuousOn
        (fun _ hp => ⟨hp.1, trivial⟩)
    simpa only [traceRegion, mem_ofPred_eq, and_assoc] using!
      hclosed.isClosed_le hcont continuous_snd.matrix_trace.continuousOn

/-- Orthogonal conjugation maps the trace region onto itself. -/
theorem image_traceRegion_orthogonal_conj [Nonempty ι]
    (b : ℝ → ℝ) {O : Matrix ι ι ℝ} (h : O * Oᵀ = 1) :
    (fun X => Oᵀ * X * O) '' traceRegion b = traceRegion b := by
  let f (X : Matrix ι ι ℝ) := Oᵀ * X * O
  change f '' traceRegion b = traceRegion b
  ext X
  constructor
  · rintro ⟨Y, hy, rfl⟩
    exact (mem_traceRegion_orthogonal_conj_iff h).2 hy
  · intro hx
    have hx' : f (O * X * Oᵀ) = X := by
      have ho : Oᵀ * O = 1 := mul_eq_one_comm.mp h
      simp only [f, ← Matrix.mul_assoc, ho, Matrix.one_mul]
      rw [Matrix.mul_assoc, ho, Matrix.mul_one]
    refine ⟨_, (mem_traceRegion_orthogonal_conj_iff h).mp ?_, hx'⟩
    change f (O * X * Oᵀ) ∈ traceRegion b
    rwa [hx']

/-- All values of a linear functional on a trace region can be found in an
eigenbasis of its symmetric part. This transports bounds, suprema and their
maximizers at once, with any enumeration of the spectrum. -/
theorem inner_values_traceRegion [Nonempty ι] (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (ι × ι)) (e : ι ≃ Fin (Fintype.card ι)) :
    {x : ℝ | ∃ Y, frobeniusEuclidean.symm Y ∈ traceRegion b ∧ x = inner ℝ v Y} =
      {x : ℝ | ∃ A : Matrix ι ι ℝ, A ∈ traceRegion b ∧
        x = ∑ i, (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ (e i) * A i i} := by
  let ν := fun i => (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ (e i)
  obtain ⟨O, hO, hdiag⟩ : ∃ O : Matrix ι ι ℝ, O * Oᵀ = 1 ∧
      Oᵀ * EuclideanSpace.symmetricMatrix v * O = diagonal ν := by
    simpa using! (EuclideanSpace.symmetricMatrix_isHermitian v).exists_unitary_diagonalization e
  have he (A : Matrix ι ι ℝ) (hA : A ∈ traceRegion b) :
      inner ℝ v (frobeniusEuclidean A) = ∑ i, ν i * (Oᵀ * A * O) i i := by
    rw [EuclideanSpace.inner_symmetricMatrix v A hA.1,
      inner_frobeniusEuclidean_orthogonal_conj _ _ O hO, hdiag,
      inner_frobeniusEuclidean_diagonal]
  ext x
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨_, (mem_traceRegion_orthogonal_conj_iff hO).2 hY, ?_⟩
    simpa only [LinearIsometryEquiv.apply_symm_apply] using he _ hY
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨B, hB, rfl⟩ := (image_traceRegion_orthogonal_conj b hO).symm.subset hA
    exact ⟨_, by simpa using hB, (he B hB).symm⟩

theorem infDist_traceRegion_orthogonal_conj [Nonempty ι]
    (b : ℝ → ℝ) (A : Matrix ι ι ℝ) {O : Matrix ι ι ℝ} (h : O * Oᵀ = 1) :
    Metric.infDist (Oᵀ * A * O) (traceRegion b) = Metric.infDist A (traceRegion b) := by
  let f (X : Matrix ι ι ℝ) := Oᵀ * X * O
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro X Y
    simp only [dist_eq_norm, f, ← sub_mul, ← mul_sub]
    simpa only [transpose_transpose] using
      frobenius_norm_orthogonal_conj (O := Oᵀ) (by simpa using h) (X - Y)
  have he : f '' traceRegion b = traceRegion b := image_traceRegion_orthogonal_conj b h
  have heq := Metric.infDist_image (x := A) (t := traceRegion b) hi
  rwa [he] at heq

end Matrix

end
