module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Data.Real.Positive

@[expose] public section

universe u v

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The relative-interior qualification for a linear map `A` is equivalent to the existence of `xHat` in the intrinsic interior of `effective_domain f` and `zHat` in the intrinsic interior of `effective_domain g` with `A xHat = zHat`. -/
theorem qualification_nonempty_iff_exists_ri_map_eq
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      A ⁻¹' intrinsicInterior ℝ (effective_domain g)).Nonempty ↔
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain f),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain g), A xHat = zHat := by
  constructor
  · rintro ⟨xHat, hxHat, hzHat⟩
    exact ⟨xHat, hxHat, A xHat, hzHat, rfl⟩
  · rintro ⟨xHat, hxHat, zHat, hzHat, hAz⟩
    refine ⟨xHat, hxHat, ?_⟩
    change A xHat ∈ intrinsicInterior ℝ (effective_domain g)
    simpa [hAz] using hzHat

/-- A dual-based proximal-gradient problem consists of a proper, lower semicontinuous, strongly convex function `f` with positive modulus, a proper, lower semicontinuous, convex function `g`, and a relative-interior qualification for their linear coupling map `A`. -/
class IsDualBasedProximalGradientProblem
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal) : Prop
    extends IsProperExtendedRealFunction f where
  f_closed : LowerSemicontinuous f
  f_strongly_convex :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)
  g_proper : IsProperExtendedRealFunction g
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  qualification :
    (intrinsicInterior ℝ (effective_domain f) ∩
      A ⁻¹' intrinsicInterior ℝ (effective_domain g)).Nonempty

namespace IsDualBasedProximalGradientProblem

/-- A dual-based proximal-gradient problem supplies both primal strong convexity and the relative-interior qualification. -/
theorem strongConvexOn_and_qualification
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    (h : IsDualBasedProximalGradientProblem f g A σ) :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal) ∧
      (intrinsicInterior ℝ (effective_domain f) ∩
        A ⁻¹' intrinsicInterior ℝ (effective_domain g)).Nonempty :=
  ⟨h.f_strongly_convex, h.qualification⟩

/-- A dual-based proximal-gradient problem has a point in the intrinsic interior of `effective_domain f` whose image under `A` lies in the intrinsic interior of `effective_domain g`. -/
theorem exists_mem_intrinsicInterior_map_eq
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    (h : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ xHat ∈ intrinsicInterior ℝ (effective_domain f),
      ∃ zHat ∈ intrinsicInterior ℝ (effective_domain g), A xHat = zHat :=
  (qualification_nonempty_iff_exists_ri_map_eq f g A).1 h.qualification

end IsDualBasedProximalGradientProblem

end
