module

public import Mathlib.Analysis.Convex.Quasiconvex
public import ReasLib.Order.Minimizer

public section

universe u v w

variable {𝕜 : Type u} {E : Type v} {β : Type w}

section

variable [Semiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
variable [PosSMulMono 𝕜 E] [PartialOrder β]

/-- A monotone or antitone function from a linearly ordered module to a partially ordered type is
quasiconvex on the whole module. -/
theorem QuasiconvexOn.of_monotone_or_antitone
    {f : E → β} (hf : Monotone f ∨ Antitone f) :
    QuasiconvexOn 𝕜 Set.univ f :=
  hf.elim Monotone.quasiconvexOn Antitone.quasiconvexOn

end

section

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β]

/-- Capping a quasiconvex function above by a constant preserves quasiconvexity on the same set. -/
theorem QuasiconvexOn.min_const
    {s : Set E} {f : E → β} (hf : QuasiconvexOn 𝕜 s f) (η : β) :
    QuasiconvexOn 𝕜 s (fun x ↦ min (f x) η) := by
  have hcap : Monotone (fun t : β ↦ min t η) := monotone_id.min monotone_const
  change QuasiconvexOn 𝕜 s ((fun t : β ↦ min t η) ∘ f)
  exact hf.monotone_comp hcap

end

section

universe x

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [CompleteLattice β]

/-- On a convex set, the pointwise supremum of an arbitrary family of quasiconvex functions
into a complete lattice is quasiconvex. -/
theorem Convex.quasiconvexOn_iSup {s : Set E} {I : Type x} {f : I → E → β}
    (hs : Convex 𝕜 s) (hf : ∀ i, QuasiconvexOn 𝕜 s (f i)) :
    QuasiconvexOn 𝕜 s (fun x ↦ ⨆ i, f i x) := by
  intro r
  have hset : {x : E | x ∈ s ∧ (⨆ i, f i x) ≤ r} =
      s ∩ ⋂ i, {x : E | x ∈ s ∧ f i x ≤ r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, iSup_le_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ ⟨hx, h i⟩⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ (h i).2⟩⟩
  rw [hset]
  exact hs.inter (convex_iInter fun i ↦ hf i r)

/-- The pointwise supremum of an arbitrary family of functions into a complete lattice that
are quasiconvex on the whole space is quasiconvex on the whole space. -/
theorem QuasiconvexOn.iSup_univ
    {I : Type x} {f : I → E → β} (hf : ∀ i, QuasiconvexOn 𝕜 Set.univ (f i)) :
    QuasiconvexOn 𝕜 Set.univ (fun x ↦ ⨆ i, f i x) :=
  convex_univ.quasiconvexOn_iSup hf

end

section

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [Preorder β]

/-- The set of feasible global minimizers of a quasiconvex function into a preorder is convex. -/
theorem QuasiconvexOn.convex_constrained_problem_solutions
    {s : Set E} {f : E → β} (hf : QuasiconvexOn 𝕜 s f) :
    Convex 𝕜 (constrained_problem_solutions f s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxS, hxMin⟩ := mem_constrained_problem_solutions_iff_mem_and_forall_le.mp hx
  obtain ⟨hyS, hyMin⟩ := mem_constrained_problem_solutions_iff_mem_and_forall_le.mp hy
  have hfeasible : a • x + b • y ∈ s :=
    (hf (f x) (x := x) ⟨hxS, le_rfl⟩ (y := y) ⟨hyS, hyMin x hxS⟩ ha hb hab).1
  refine mem_constrained_problem_solutions_iff_mem_and_forall_le.mpr ⟨hfeasible, ?_⟩
  intro z hz
  exact (hf (f z) (x := x) ⟨hxS, hxMin z hz⟩ (y := y) ⟨hyS, hyMin z hz⟩ ha hb hab).2

end
