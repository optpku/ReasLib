module

public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual block proximal-gradient problem has a proper, lower semicontinuous,
strongly convex primal term with positive modulus, proper lower semicontinuous convex
block terms, and a point common to the intrinsic interiors of all effective domains. -/
class IsDualBlockProximalGradientProblem
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (σ : Set.Ioi (0 : ℝ)) : Prop
    extends IsProperExtendedRealFunction f where
  f_closed : LowerSemicontinuous f
  f_strongly_convex :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  qualification :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty

/-- The intersection of the intrinsic interiors of a primal effective domain and all block
effective domains is nonempty exactly when one point belongs to every such intrinsic interior. -/
theorem qualification_nonempty_iff_exists_mem_intrinsicInterior
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty ↔
      ∃ xHat,
        xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  constructor
  · rintro ⟨xHat, hxHat⟩
    exact ⟨xHat, hxHat.1, by simpa [Set.mem_iInter] using hxHat.2⟩
  · rintro ⟨xHat, hxHat, hxHatBlocks⟩
    refine ⟨xHat, ?_⟩
    exact ⟨hxHat, by simpa [Set.mem_iInter] using hxHatBlocks⟩

namespace IsDualBlockProximalGradientProblem

/-- A dual block proximal-gradient problem has a point in the intrinsic interior of the primal
effective domain and in the intrinsic interior of every block effective domain. -/
theorem exists_mem_intrinsicInterior
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : Set.Ioi (0 : ℝ)}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    ∃ xHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
      ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) :=
  (qualification_nonempty_iff_exists_mem_intrinsicInterior f g).1 h.qualification

end IsDualBlockProximalGradientProblem

end
