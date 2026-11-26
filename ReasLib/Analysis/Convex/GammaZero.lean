module

public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.ProperFunction

@[expose] public section

universe u v

namespace ERealFunction

variable {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]

/-- `Γ₀(H)` is the set of lower semicontinuous `]-∞,+∞]`-valued functions on `H` that
are Jensen convex on their nonempty effective domains. These conditions ensure properness. -/
def gammaZero (H : Type u) [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] :
    Set (H → Set.Ioi (⊥ : EReal)) :=
  {f | LowerSemicontinuous (fun x : H ↦ (f x : EReal)) ∧ IsConvexOn f (effectiveDomain f)}

notation "Γ₀(" H ")" => gammaZero H

/-- Membership in `Γ₀(H)` means lower semicontinuity together with Jensen convexity on the
nonempty effective domain. -/
@[simp] theorem mem_gammaZero_iff {f : H → Set.Ioi (⊥ : EReal)} :
    f ∈ Γ₀(H) ↔
      LowerSemicontinuous (fun x : H ↦ (f x : EReal)) ∧ IsConvexOn f (effectiveDomain f) :=
  Iff.rfl

/-- Precomposing a `Γ₀(K)` function with a continuous linear equivalence preserves membership in
`Γ₀`. -/
theorem mem_gammaZero_comp_continuousLinearEquiv
    {K : Type v} [TopologicalSpace K] [AddCommGroup K] [Module ℝ K]
    {f : K → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(K))
    (e : H ≃L[ℝ] K) :
    f ∘ e ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff] at hf ⊢
  constructor
  · exact hf.1.comp e.continuous
  · refine ⟨?_, subset_rfl, ?_⟩
    · rcases hf.2.nonempty with ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      rw [mem_effectiveDomain_iff] at hy ⊢
      simpa [Function.comp] using hy
    · intro x hx y hy a ha0 ha1
      have hx' : e x ∈ effectiveDomain f := by
        rw [mem_effectiveDomain_iff] at hx ⊢
        simpa [Function.comp] using hx
      have hy' : e y ∈ effectiveDomain f := by
        rw [mem_effectiveDomain_iff] at hy ⊢
        simpa [Function.comp] using hy
      simpa [Function.comp, map_add, map_smul] using
        hf.2.ineq (x := e x) hx' (y := e y) hy' (α := a) ha0 ha1

/-- A proper member of `gamma H` becomes a member of `Γ₀(H)` through `properIoi`. -/
theorem properIoi_mem_gammaZero_of_mem_gamma
    [SequentialSpace H] {f : H → EReal} (hproper : IsProperExtendedRealFunction f)
    (hf : f ∈ gamma H) : properIoi f hproper ∈ Γ₀(H) := by
  rw [mem_gamma_iff] at hf
  rw [mem_gammaZero_iff]
  refine ⟨hf.2, hproper.effective_domain_nonempty, subset_rfl, ?_⟩
  intro x _ y _ a ha0 ha1
  exact hf.1 ha0.le ha1.le

/-- A real-valued function whose extended-real lift belongs to `gamma H` yields a member of
`Γ₀(H)` by packaging its values in `]-∞,+∞]`. -/
theorem toEReal_mem_gammaZero_of_mem_gamma
    [SequentialSpace H] {f : H → ℝ} (hf : (fun x : H ↦ (f x : EReal)) ∈ gamma H) :
    properIoi f.toEReal (Function.toEReal_isProper f) ∈ Γ₀(H) :=
  properIoi_mem_gammaZero_of_mem_gamma (Function.toEReal_isProper f) hf

/-- The underlying extended-real-valued function of a member of `Γ₀(H)` belongs to
`gamma H` when `H` is sequential. -/
theorem asEReal_mem_gamma_of_mem_gammaZero
    [SequentialSpace H] {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    f.asEReal ∈ gamma H := by
  rw [mem_gamma_iff]
  exact ⟨isConvex_of_convex_epigraph f hf.2.convex_realEpigraph, hf.1⟩

/-- A member of `Γ₀(H)` never takes the value `⊥` and has nonempty effective domain. -/
theorem isProper_of_mem_gammaZero {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    IsProperExtendedRealFunction (fun x : H ↦ (f x : EReal)) :=
  ⟨fun x ↦ (f x).2.ne', hf.2.nonempty⟩

/-- The underlying extended-real-valued function of a member of `Γ₀(H)` has a convex
real-height epigraph. -/
theorem convex_epigraph_asEReal_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    Convex ℝ (realEpigraph f.asEReal) :=
  hf.2.convex_realEpigraph

/-- Every real sublevel set of a member of `Γ₀(H)` is convex. -/
theorem convex_lowerLevelSet_asEReal_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (ξ : ℝ) :
    Convex ℝ (realSublevelSet f.asEReal ξ) :=
  convex_lowerLevelSet_of_convex_epigraph f.asEReal
    (convex_epigraph_asEReal_of_mem_gammaZero hf) ξ

end ERealFunction
