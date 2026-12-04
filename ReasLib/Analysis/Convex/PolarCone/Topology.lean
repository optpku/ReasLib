/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.PolarCone
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.WeakDual

@[expose] public section

/-- The dual cone of a set under a real bilinear pairing is closed when the right
module is a finite-dimensional Hausdorff topological vector space. -/
theorem PointedCone.isClosed_dual_of_finiteDimensional {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N]
    [T2Space N] [FiniteDimensional ℝ N]
    (p : M →ₗ[ℝ] N →ₗ[ℝ] ℝ) (s : Set M) :
    IsClosed (PointedCone.dual p s : Set N) :=
  PointedCone.isClosed_dual fun x => (p x).continuous_of_finiteDimensional

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If a functional is nonpositive on `K`, then it is nonpositive on `closure K`. -/
lemma closure_subset_polarCone_polar [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (K : Set E) :
    closure K ⊆
        PointedCone.dual (R := ℝ)
          ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip ((↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E))) := by
  intro x hx
  refine (mem_polarCone_polar_iff (E := E) (K := K) (x := x)).2 ?_
  intro φ hφ
  have hcont : Continuous fun x : E => φ x := by
    simpa using
      (LinearMap.continuous_of_finiteDimensional (f := (φ : E →ₗ[ℝ] ℝ)))
  have hclosed : IsClosed {x : E | φ x ≤ 0} := by
    simpa [Set.preimage, Set.mem_Iic] using (isClosed_Iic.preimage hcont)
  have hsubset : K ⊆ {x : E | φ x ≤ 0} := by
    intro y hy
    exact hφ y hy
  have hx' : x ∈ {x : E | φ x ≤ 0} := (closure_minimal hsubset hclosed) hx
  simpa using hx'


/-- The polar of `polarCone K` is contained in `closure K` for a nonempty convex cone `K`. -/
lemma polarCone_polar_subset_closure_of_convexCone [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (K : ConvexCone ℝ E)
    (hKne : (K : Set E).Nonempty) :
    (PointedCone.dual (R := ℝ)
          ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip
          ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) : Set E) ⊆
      closure (K : Set E) := by
  intro x hx
  by_contra hxcl
  have hKcl_ne : ((K.closure : ConvexCone ℝ E) : Set E).Nonempty := by
    simpa [ConvexCone.coe_closure] using hKne.closure
  have hKcl_closed : IsClosed ((K.closure : ConvexCone ℝ E) : Set E) := by
    simp [ConvexCone.coe_closure]
  classical
  rcases
      (ConvexCone.canLift (𝕜 := ℝ) (E := E)).prf K.closure ⟨hKcl_ne, hKcl_closed⟩ with
    ⟨C, hCeq⟩
  have hxC : x ∉ (C : Set E) := by
    intro hxC
    have hxC' : x ∈ ((↑C : ConvexCone ℝ E) : Set E) := by simpa using hxC
    have hxKcl : x ∈ (K.closure : Set E) := by simpa [hCeq] using hxC'
    have hxcl' : x ∈ closure (K : Set E) := by simpa [ConvexCone.coe_closure] using hxKcl
    exact hxcl hxcl'
  obtain ⟨f, hfC, hfx⟩ := ProperCone.hyperplane_separation_point (C := C) (x₀ := x) hxC
  let φ : Module.Dual ℝ E := -(f : E →ₗ[ℝ] ℝ)
  have hφK : ∀ y, y ∈ (K : Set E) → φ y ≤ 0 := by
    intro y hy
    have hyC : y ∈ (C : Set E) := by
      have hycl : y ∈ closure (K : Set E) := subset_closure hy
      have hyKcl : y ∈ (K.closure : Set E) := by simpa [ConvexCone.coe_closure] using hycl
      have hyC' : y ∈ ((↑C : ConvexCone ℝ E) : Set E) := by simpa [hCeq] using hyKcl
      simpa using hyC'
    have hfnonneg : 0 ≤ f y := hfC y hyC
    have : -(f y) ≤ 0 := (neg_nonpos).2 hfnonneg
    simpa [φ] using this
  have hxle : φ x ≤ 0 := by
    have hx' := (mem_polarCone_polar_iff (E := E) (K := (K : Set E)) (x := x)).1 hx
    exact hx' φ hφK
  have hxpos : 0 < φ x := by
    have : 0 < -(f x) := (neg_pos).2 hfx
    simpa [φ] using this
  exact (not_lt_of_ge hxle) hxpos

/-- The algebraic evaluation bipolar of a nonempty convex cone in a finite-dimensional
Hausdorff locally convex real module is its closure. -/
theorem polarCone_polar_eq_closure [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    (K : ConvexCone ℝ E) (hKne : (K : Set E).Nonempty) :
    PointedCone.dual (R := ℝ)
        ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip
        ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) =
      closure (K : Set E) := by
  ext x
  constructor
  · intro hx
    exact polarCone_polar_subset_closure_of_convexCone (E := E) (K := K) hKne hx
  · intro hx
    exact closure_subset_polarCone_polar (E := E) (K := (K : Set E)) hx

/-- The algebraic polar cone is closed in the weak topology induced by point evaluations. -/
theorem isClosed_polarCone_weak (K : Set E) :
    @IsClosed (WeakBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip)
      (WeakBilin.instTopologicalSpace _)
      (polar_cone K : Set (Module.Dual ℝ E)) := by
  change @IsClosed (Module.Dual ℝ E)
    (WeakBilin.instTopologicalSpace (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip)
    (PointedCone.dual (-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) K : Set (Module.Dual ℝ E))
  refine @PointedCone.isClosed_dual ℝ E (Module.Dual ℝ E) _ _ _ _ _ _ _ _ _
    (WeakBilin.instTopologicalSpace (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip)
    _ _ ?_
  intro x
  exact (WeakBilin.eval_continuous
    (B := (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip) x).neg

/-- The algebraic polar cone of a convex cone is weakly closed and convex, and contains zero. -/
theorem isClosed_convex_polarCone_and_zero_mem (K : ConvexCone ℝ E) :
    @IsClosed (WeakBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip)
      (WeakBilin.instTopologicalSpace _)
      (polar_cone (K : Set E) : Set (Module.Dual ℝ E)) ∧
      Convex ℝ (polar_cone (K : Set E) : Set (Module.Dual ℝ E)) ∧
        (0 : Module.Dual ℝ E) ∈ polar_cone (K : Set E) :=
  ⟨isClosed_polarCone_weak (K : Set E), (polar_cone (K : Set E)).convex,
    (polar_cone (K : Set E)).zero_mem⟩

/-- If every linear functional is continuous (e.g. in finite dimension), then polar membership
extends from a set to its topological closure. -/
lemma polarCone_subset_polarCone_closure
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (K : Set E) :
    (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E)) ⊆ (↑(polar_cone (E := E) (closure K)) : Set (Module.Dual ℝ E)) := by
  intro φ hφ
  have hφK : ∀ x, x ∈ K → φ x ≤ 0 :=
    (mem_polarCone_iff (E := E) (K := K) (φ := φ)).1 hφ
  have hclosed : IsClosed ({x : E | φ x ≤ 0} : Set E) := by
    have hclosed' : IsClosed ((fun x : E => φ x) ⁻¹' Set.Iic (0 : ℝ)) :=
      (isClosed_Iic : IsClosed (Set.Iic (0 : ℝ))).preimage (φ.continuous_of_finiteDimensional)
    simpa [Set.preimage, Set.Iic] using hclosed'
  have hKsub : K ⊆ {x : E | φ x ≤ 0} := by
    intro x hx
    exact hφK x hx
  have hclsub : closure K ⊆ {x : E | φ x ≤ 0} :=
    closure_minimal hKsub hclosed
  refine (mem_polarCone_iff (E := E) (K := closure K) (φ := φ)).2 ?_
  intro x hx
  exact hclsub hx
/-- In finite dimension, a functional nonpositive on a set is nonpositive on every subset
of its closure. -/
theorem mem_polarCone_of_subset_closure
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E]
    {A B : Set E} {φ : Module.Dual ℝ E} (hA : A ⊆ closure B)
    (hφ : φ ∈ (polar_cone B : Set (Module.Dual ℝ E))) :
    φ ∈ (polar_cone A : Set (Module.Dual ℝ E)) := by
  exact polarCone_antitone hA (polarCone_subset_polarCone_closure B hφ)


/-- In finite dimension, the polar cone of the closure of a convex cone is the polar cone
of the original cone. -/
theorem polarCone_closure_eq [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E]
    (K : ConvexCone ℝ E) :
    (↑(polar_cone (E := E) (closure (K : Set E))) : Set (Module.Dual ℝ E)) = (↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E)) := by
  apply le_antisymm
  ·
    exact
      polarCone_antitone (E := E) (A := (K : Set E)) (B := closure (K : Set E))
        subset_closure
  ·
    simpa using
      polarCone_subset_polarCone_closure (E := E) (K := (K : Set E))

/-- If a set of functionals lies in a closed algebraic polar cone, the closure of its
convex-cone hull also lies in that polar cone. -/
theorem closure_hull_subset_polar_cone [TopologicalSpace (Module.Dual ℝ E)]
    {K : Set E} {T : Set (Module.Dual ℝ E)}
    (hT : T ⊆ (polar_cone K : Set (Module.Dual ℝ E)))
    (hclosed : IsClosed (polar_cone K : Set (Module.Dual ℝ E))) :
    closure (ConvexCone.hull ℝ T : Set (Module.Dual ℝ E)) ⊆
      (polar_cone K : Set (Module.Dual ℝ E)) :=
  closure_minimal
    ((ConvexCone.hull_le_iff (C := (polar_cone K : ConvexCone ℝ (Module.Dual ℝ E)))).mpr hT)
    hclosed

/-- In a finite-dimensional Hausdorff real topological vector space, an arbitrary set
and its closure have the same algebraic polar cone. -/
theorem polar_cone_closure_eq_set [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (K : Set E) :
    (polar_cone (closure K) : Set (Module.Dual ℝ E)) =
      (polar_cone K : Set (Module.Dual ℝ E)) :=
  Set.Subset.antisymm (polarCone_antitone subset_closure) (polarCone_subset_polarCone_closure K)

end

namespace WeakBilin

/-- A point outside the weak closure of the convex cone generated by a nonempty set can be
strictly separated from that closure by evaluation against the other side of the pairing. -/
theorem exists_eval_sep_of_not_mem_closure_hull
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {s : Set (WeakBilin B)} {x : WeakBilin B}
    (hs : s.Nonempty) (hx : x ∉ closure (ConvexCone.hull ℝ s : Set (WeakBilin B))) :
    ∃ y : Y, (∀ z ∈ closure (ConvexCone.hull ℝ s : Set (WeakBilin B)), B z y ≤ 0) ∧
      0 < B x y := by
  classical
  let K := ConvexCone.hull ℝ s
  have hK : (K : Set (WeakBilin B)).Nonempty := hs.mono ConvexCone.subset_hull
  have hne : (K.closure : Set (WeakBilin B)).Nonempty := by
    simpa only [ConvexCone.coe_closure] using hK.closure
  have hclosed : IsClosed (K.closure : Set (WeakBilin B)) := by
    rw [ConvexCone.coe_closure]
    exact isClosed_closure
  obtain ⟨C, hC⟩ := (ConvexCone.canLift (𝕜 := ℝ) (E := WeakBilin B)).prf
    K.closure ⟨hne, hclosed⟩
  have hcarrier : (C : Set (WeakBilin B)) = closure (K : Set (WeakBilin B)) := by
    change ((C : ConvexCone ℝ (WeakBilin B)) : Set (WeakBilin B)) = _
    rw [hC, ConvexCone.coe_closure]
  have hxC : x ∉ (C : Set (WeakBilin B)) := by
    rwa [hcarrier]
  have hloc : LocallyConvexSpace ℝ (WeakBilin B) := WeakBilin.locallyConvexSpace (B := B)
  obtain ⟨sep, hsep, hxsep⟩ :=
    @ProperCone.hyperplane_separation_point (WeakBilin B) (WeakBilin.instTopologicalSpace B)
      (WeakBilin.instAddCommGroup B) (WeakBilin.instIsTopologicalAddGroup B) _
      (WeakBilin.instContinuousSMul B) hloc x C hxC
  obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective B (-sep)
  have heval (z : WeakBilin B) : B z y = -sep z :=
    congrArg (fun l : (WeakBilin B) →L[ℝ] ℝ => l z) hy
  refine ⟨y, ?_, ?_⟩
  · intro z hz
    rw [heval]
    have hzC : z ∈ (C : Set (WeakBilin B)) := by rwa [hcarrier]
    exact neg_nonpos.mpr (hsep z hzC)
  · rw [heval]
    exact neg_pos.mpr hxsep

end WeakBilin
