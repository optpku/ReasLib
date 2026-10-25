import ReasLib
noncomputable section
open Set InnerProductSpace

-- The forward Riesz view works without completeness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x z : E} :
    z∈innerProductSubdifferentialWithinAt f s x ↔ toDualMap ℝ E z∈subdifferentialWithinAt f s x :=
  mem_innerProductSubdifferentialWithinAt_iff

-- The global vector view is exactly the existing EReal-backed interface.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) :
    innerProductSubdifferentialWithinAt f univ x = innerProductSubdifferentialAt f x :=
  innerProductSubdifferentialWithinAt_univ f x

-- Zero support optimality only needs a seminormed space and arbitrary real function.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} :
    (0 : StrongDual ℝ E)∈subdifferentialWithinAt f s x ↔ IsMinOn f s x :=
  zero_mem_subdifferentialWithinAt_iff

-- The same optimality result transports to vectors, without a CompleteSpace instance.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} :
    (0:E)∈innerProductSubdifferentialWithinAt f s x ↔ IsMinOn f s x := by
  rw [mem_innerProductSubdifferentialWithinAt_iff]
  simpa only [map_zero] using (zero_mem_subdifferentialWithinAt_iff (f:=f) (s:=s) (x:=x))

-- Empty-domain minima and zero supports do not require base-point membership.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) :
    (0:E)∈innerProductSubdifferentialWithinAt f ∅ x := by
  rw [mem_innerProductSubdifferentialWithinAt_iff,map_zero]
  exact zero_mem_subdifferentialWithinAt_iff.mpr (by intro y hy; cases hy)

-- A support can be based outside a nonempty domain.
example : (1:ℝ)∉({0}:Set ℝ) ∧
    (1:ℝ)∈innerProductSubdifferentialWithinAt (fun _ : ℝ ↦ (0:ℝ)) {0} 1 := by
  constructor
  · norm_num
  · rw [mem_innerProductSubdifferentialWithinAt_iff,mem_subdifferentialWithinAt]
    intro y hy
    have hy0 : y=0 := Set.mem_singleton_iff.mp hy
    subst y
    norm_num

-- The inverse Riesz transport retains the required completeness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {x : E} {g : StrongDual ℝ E}
    (hg : g∈subdifferentialWithinAt f s x) :
    (toDual ℝ E).symm g∈innerProductSubdifferentialWithinAt f s x := by
  rw [mem_innerProductSubdifferentialWithinAt_iff,← toDual_apply_eq_toDualMap_apply,
    (toDual ℝ E).apply_symm_apply]
  exact hg

-- Restriction can start from any domain, rather than only univ.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s t : Set E} {x : E} {g : StrongDual ℝ E}
    (h : t⊆s) (hg : g∈subdifferentialWithinAt f s x) :
    g∈subdifferentialWithinAt f t x := subdifferentialWithinAt_antitone h hg

-- Existing global vector clients use the same zero-support optimality interface.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} : (0:E)∈innerProductSubdifferentialAt f x ↔ IsMinOn f univ x := by
  rw [← innerProductSubdifferentialWithinAt_univ,mem_innerProductSubdifferentialWithinAt_iff]
  simpa only [map_zero] using (zero_mem_subdifferentialWithinAt_iff (f:=f) (s:=univ) (x:=x))

-- Domain restriction transports across the vector view as well.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s t : Set E} {x z : E} (h : t⊆s)
    (hz : z∈innerProductSubdifferentialWithinAt f s x) :
    z∈innerProductSubdifferentialWithinAt f t x := by
  rw [mem_innerProductSubdifferentialWithinAt_iff] at hz ⊢
  exact subdifferentialWithinAt_antitone h hz
