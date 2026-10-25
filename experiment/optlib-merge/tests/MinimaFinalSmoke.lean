import ReasLib
open Set

example {𝕜 E F:Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DenselyOrdered 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder F]
    {s:Set E} {f:E→F} {x y:E} (hf:StrictQuasiconvexOn 𝕜 s f)
    (hx:IsMinOn f s x) (hy:IsMinOn f s y) (hxs:x∈s) (hys:y∈s) : x=y :=
  hf.eq_of_isMinOn hx hy hxs hys

example : StrictQuasiconvexOn ℤ univ (fun _:ℤ=>(0:ℝ)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy a b ha hb hab
  omega

example : IsMinOn (fun _:ℤ=>(0:ℝ)) univ (0:ℤ) ∧
    IsMinOn (fun _:ℤ=>(0:ℝ)) univ (1:ℤ) := by
  exact ⟨isMinOn_const,isMinOn_const⟩

example {𝕜 E:Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    (s:Set E) (f:E→ℕ) (hs:Convex 𝕜 s)
    (hf:∀⦃x⦄,x∈s→∀⦃y⦄,y∈s→x≠y→∀⦃a b:𝕜⦄,
      0<a→0<b→a+b=1→f (a • x+b • y)<max (f x) (f y)) :
    StrictQuasiconvexOn 𝕜 s f := ⟨hs,hf⟩

example {E:Type*} [AddCommMonoid E] [SMul ℝ E] {s:Set E} {f:E→ℕ} {x y:E}
    (hf:StrictQuasiconvexOn ℝ s f) (hx:IsMinOn f s x) (hy:IsMinOn f s y)
    (hxs:x∈s) (hys:y∈s) : x=y := hf.eq_of_isMinOn hx hy hxs hys
