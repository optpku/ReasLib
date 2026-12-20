/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Polytopes

A polytope is the convex hull of a finite set. Over the reals these hulls are
compact in topological vector spaces and bounded in finite coordinate spaces.
The module relates finite hulls to the compact convex polytope predicate and
proves preservation under continuous linear equivalences, Minkowski addition,
and convex hulls of finite unions.

For a nonempty subset of a coordinate polytope, the translation vectors that
carry the subset onto the entire polytope form a possibly empty polytope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

namespace Set

variable (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

/-- A subset `Q` of a `𝕜`-module is a polytope if `Q` is the convex hull of a finite set of vectors. -/
def IsPolytope (Q : Set E) : Prop :=
  ∃ V : Set E, V.Finite ∧ Q = convexHull 𝕜 V

/-- A polytope in `ℝ^n` is bounded because the convex hull of a finite set is bounded. -/
theorem IsPolytope.isBounded {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : Q.IsPolytope ℝ) :
    Bornology.IsBounded Q := by
  rcases hQ with ⟨V, hV, rfl⟩
  exact isBounded_convexHull.2 hV.isBounded

/-- The convex hull of a finite set in a real topological vector space is compact. -/
theorem IsPolytope.isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {C : Set E} (hC : C.IsPolytope ℝ) : IsCompact C := by
  rcases hC with ⟨T, hT, rfl⟩
  exact hT.isCompact_convexHull ℝ

/-- A compact convex polytope presented as the convex hull of finitely many vertices. -/
def IsCompactConvexPolytope {E : Type u} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (X : Set E) : Prop :=
  IsCompact X ∧ Convex ℝ X ∧
    ∃ vertices : Finset E, X = convexHull ℝ (vertices : Set E)

/-- Compact convex polytopes are exactly compact convex finite convex hulls. -/
theorem isCompactConvexPolytope_iff {E : Type u} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {X : Set E} :
    IsCompactConvexPolytope X ↔
      IsCompact X ∧ Convex ℝ X ∧
        ∃ vertices : Finset E, X = convexHull ℝ (vertices : Set E) := by
  -- Unfolding the predicate exposes the same compact convex finite-hull data.
  rfl

/-- A set is a compact convex polytope if and only if it is compact and is a polytope over `ℝ`. -/
theorem isCompactConvexPolytope_iff_isCompact_and_isPolytope {E : Type u}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] {X : Set E} :
    IsCompactConvexPolytope X ↔ IsCompact X ∧ X.IsPolytope ℝ := by
  rw [isCompactConvexPolytope_iff]
  constructor
  · rintro ⟨hcompact, _, vertices, hX⟩
    exact ⟨hcompact, (vertices : Set E), vertices.finite_toSet, hX⟩
  · rintro ⟨hcompact, vertices, hfinite, hX⟩
    refine ⟨hcompact, ?_, hfinite.toFinset, ?_⟩
    · exact hX.symm ▸ convex_convexHull ℝ vertices
    · rwa [hfinite.coe_toFinset]

/-- The convex hull of a finite set in a topological real vector space is a compact
convex polytope. -/
theorem Finite.isCompactConvexPolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {s : Set E} (hs : s.Finite) :
    Set.IsCompactConvexPolytope (convexHull ℝ s) := by
  -- Compactness and convexity are the standard finite-hull facts, and the finset of
  -- the finite set presents the hull as a finite convex hull.
  refine ⟨hs.isCompact_convexHull ℝ, convex_convexHull ℝ s, hs.toFinset, ?_⟩
  rw [hs.coe_toFinset]

end Set

universe u

/-- A continuous linear equivalence sends a polytope to a polytope by mapping a finite
generating set to a finite generating set of the image. -/
theorem isPolytope_image_continuousLinearEquiv
    {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F)
    {Q : Set E}
    (hQ : Q.IsPolytope ℝ) :
    (e '' Q).IsPolytope ℝ := by
  rcases hQ with ⟨V, hV, hVQ⟩
  refine ⟨(e : E → F) '' V, hV.image e, ?_⟩
  calc
    e '' Q = e '' convexHull ℝ V := by rw [hVQ]
    _ = convexHull ℝ (e '' V) := by
          simpa using (LinearMap.image_convexHull e.toLinearMap V)

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- a polytope admits a `Fin`-indexed vertex family whose convex hull is
exactly that polytope. -/
lemma Set.IsPolytope.exists_fin_convexHull
    (Q : Set (Fin n → ℝ))
    (hQ_polytope : Q.IsPolytope ℝ) :
    ∃ p : ℕ, ∃ vertices : Fin p → Fin n → ℝ, Q = convexHull ℝ (Set.range vertices) := by
  rcases hQ_polytope with ⟨V, hV_finite, hQ_eq⟩
  let s : Finset (Fin n → ℝ) := hV_finite.toFinset
  let vertices : Fin s.card → Fin n → ℝ := fun i ↦ ((Finset.equivFin s).symm i).1
  have hV_range : Set.range vertices = V := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi_mem : (((Finset.equivFin s).symm i).1) ∈ (s : Set (Fin n → ℝ)) :=
        ((Finset.equivFin s).symm i).2
      simpa [vertices, s] using hi_mem
    · intro hx
      have hx' : x ∈ (s : Set (Fin n → ℝ)) := by simpa [s] using hx
      refine ⟨(Finset.equivFin s) ⟨x, hx'⟩, ?_⟩
      simp [vertices]
  -- Reindexing does not change the finite convex hull.
  exact ⟨s.card, vertices, by rw [hQ_eq, ← hV_range]⟩

open scoped Pointwise

/-- The Minkowski sum of two polytopes is a polytope. -/
theorem Set.IsPolytope.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : Set E} (hP : P.IsPolytope ℝ) (hQ : Q.IsPolytope ℝ) :
    (P + Q).IsPolytope ℝ := by
  rcases hP with ⟨V, hV, rfl⟩
  rcases hQ with ⟨W, hW, rfl⟩
  exact ⟨V + W, hV.add hW, (convexHull_add V W).symm⟩

/-- The convex hull of the union of a finite family of polytopes is a polytope. -/
theorem Set.IsPolytope.convexHull_iUnion {ι E : Type*} [Finite ι]
    [AddCommMonoid E] [Module ℝ E] (Q : ι → Set E)
    (hQ : ∀ i, (Q i).IsPolytope ℝ) :
    (convexHull ℝ (⋃ i, Q i)).IsPolytope ℝ := by
  classical
  choose V hV hQV using hQ
  refine ⟨⋃ i, V i, Set.finite_iUnion hV, ?_⟩
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    rw [hQV i] at hi
    exact convexHull_mono (Set.subset_iUnion V i) hi
  · apply convexHull_mono
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hQV i ▸ subset_convexHull ℝ (V i) hi⟩

end

namespace Set

/-- A nonempty compact set in `ℝ^n` invariant under translation
by `d` must satisfy `d = 0`. -/
private lemma eq_zero_of_compact_add_singleton_eq_self
    {n : ℕ} {C : Set (Fin n → ℝ)} {d : Fin n → ℝ}
    (hCcompact : IsCompact C)
    (hCnonempty : C.Nonempty)
    (htranslate : C + {d} = C) :
    d = 0 := by
  have hcontFun : Continuous (fun x : Fin n → ℝ => x ⬝ᵥ d) := by
    exact continuous_id.dotProduct continuous_const
  have hcont : ContinuousOn (fun x : Fin n → ℝ => x ⬝ᵥ d) C := hcontFun.continuousOn
  rcases hCcompact.exists_isMaxOn hCnonempty hcont with ⟨x, hxC, hxMax⟩
  have hxPlusMemAdd : x + d ∈ C + {d} := by
    refine Set.mem_add.2 ?_
    refine ⟨x, hxC, d, ?_, ?_⟩
    · simp
    · rfl
  have hxPlusMem : x + d ∈ C := by
    simpa [htranslate] using hxPlusMemAdd
  have hmaxIneq : (x + d) ⬝ᵥ d ≤ x ⬝ᵥ d := by
    exact (isMaxOn_iff.mp hxMax) (x + d) hxPlusMem
  have hddLeZero : d ⬝ᵥ d ≤ 0 := by
    have hsumIneq : x ⬝ᵥ d + d ⬝ᵥ d ≤ x ⬝ᵥ d := by
      simpa [add_dotProduct] using hmaxIneq
    linarith
  have hzeroLeDd : 0 ≤ d ⬝ᵥ d := by
    simpa [dotProduct] using (Finset.sum_nonneg (fun i hi => mul_self_nonneg (d i)))
  have hddEqZero : d ⬝ᵥ d = 0 := le_antisymm hddLeZero hzeroLeDd
  exact (dotProduct_self_eq_zero.mp hddEqZero)

/-- If two translates of a nonempty subset `S` of a compact coordinate set `C`
both equal `C`, their translation vectors coincide. -/
lemma eq_of_add_singleton_eq_of_isCompact
    {n : ℕ} {C S : Set (Fin n → ℝ)} {y₀ y : Fin n → ℝ}
    (hSnonempty : S.Nonempty)
    (hSC : S ⊆ C)
    (hCcompact : IsCompact C)
    (hy₀ : S + {y₀} = C)
    (hy : S + {y} = C) :
    y = y₀ := by
  have hCnonempty : C.Nonempty := by
    rcases hSnonempty with ⟨s, hsS⟩
    exact ⟨s, hSC hsS⟩
  let d : Fin n → ℝ := y - y₀
  have htranslateSubsetLeft : C + {d} ⊆ C := by
    intro z hz
    rcases Set.mem_add.1 hz with ⟨c, hcC, u, huSingleton, hzu⟩
    have huEq : u = d := by
      simpa using huSingleton
    have hcS : c ∈ S + {y₀} := by
      simpa [hy₀] using hcC
    rcases Set.mem_add.1 hcS with ⟨s, hsS, v, hvSingleton, hsv⟩
    have hvEq : v = y₀ := by
      simpa using hvSingleton
    have hzEq : z = s + y := by
      calc
        z = c + u := by
          simpa using hzu.symm
        _ = c + d := by
          rw [huEq]
        _ = (s + v) + d := by
          rw [hsv]
        _ = (s + y₀) + d := by
          rw [hvEq]
        _ = s + y := by
          dsimp [d]
          abel_nf
    have hsAddMem : s + y ∈ S + {y} := by
      refine Set.mem_add.2 ?_
      refine ⟨s, hsS, y, ?_, ?_⟩
      · simp
      · rfl
    have hzMemTranslate : z ∈ S + {y} := by
      exact hzEq ▸ hsAddMem
    have hzMemC : z ∈ C := by
      simpa [hy] using hzMemTranslate
    exact hzMemC
  have htranslateSubsetRight : C ⊆ C + {d} := by
    intro z hzC
    have hzS : z ∈ S + {y} := by
      simpa [hy] using hzC
    rcases Set.mem_add.1 hzS with ⟨s, hsS, u, huSingleton, hzu⟩
    have huEq : u = y := by
      simpa using huSingleton
    have hsAddMemY₀ : s + y₀ ∈ S + {y₀} := by
      refine Set.mem_add.2 ?_
      refine ⟨s, hsS, y₀, ?_, ?_⟩
      · simp
      · rfl
    have hsAddMemC : s + y₀ ∈ C := by
      simpa [hy₀] using hsAddMemY₀
    have hzEq : z = (s + y₀) + d := by
      calc
        z = s + u := by
          simpa using hzu.symm
        _ = s + y := by
          rw [huEq]
        _ = (s + y₀) + d := by
          dsimp [d]
          abel_nf
    have hzMemAdd : z ∈ C + {d} := by
      refine Set.mem_add.2 ?_
      refine ⟨s + y₀, hsAddMemC, d, ?_, ?_⟩
      · simp
      · exact hzEq.symm
    exact hzMemAdd
  have htranslate : C + {d} = C := by
    exact Set.Subset.antisymm htranslateSubsetLeft htranslateSubsetRight
  have hdEqZero : d = 0 :=
    eq_zero_of_compact_add_singleton_eq_self
      (C := C) (d := d) hCcompact hCnonempty htranslate
  have hySubEqZero : y - y₀ = 0 := by
    simpa [d] using hdEqZero
  exact sub_eq_zero.mp hySubEqZero

/-- Both the empty set and every singleton in `ℝ^n` are
polytopes. -/
private lemma isPolytope_empty_and_singleton
    (n : ℕ) :
    IsPolytope ℝ (∅ : Set (Fin n → ℝ)) ∧
      ∀ y₀ : Fin n → ℝ, IsPolytope ℝ ({y₀} : Set (Fin n → ℝ)) := by
  constructor
  · refine ⟨∅, Set.finite_empty, ?_⟩
    simp
  · intro y₀
    refine ⟨{y₀}, Set.finite_singleton y₀, ?_⟩
    simp

/-- Let `C ⊆ ℝ^n` be a convex polytope and let `S ⊆ C` be nonempty. For
`y ∈ ℝ^n`, define the translate `S + {y}` and `D := {y | S + {y} = C}`. Then `D` is a
possibly empty convex polytope in `ℝ^n`. -/
theorem IsPolytope.setOf_translate_eq
    (n : ℕ) (C S : Set (Fin n → ℝ)) :
    IsPolytope ℝ C →
      S.Nonempty →
        S ⊆ C →
          IsPolytope ℝ {y : Fin n → ℝ | S + {y} = C} := by
  intro hCpoly hSnonempty hSC
  let D : Set (Fin n → ℝ) := {y : Fin n → ℝ | S + {y} = C}
  change IsPolytope ℝ D
  by_cases hDne : D.Nonempty
  · rcases hDne with ⟨y₀, hy₀⟩
    have hCcompact : IsCompact C :=
      hCpoly.isCompact
    have hDeqSingleton : D = ({y₀} : Set (Fin n → ℝ)) := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀, ?_⟩
      intro y hyD
      exact
        eq_of_add_singleton_eq_of_isCompact
          (C := C) (S := S) (y₀ := y₀) (y := y)
          hSnonempty hSC hCcompact hy₀ hyD
    have hSingletonPoly : IsPolytope ℝ ({y₀} : Set (Fin n → ℝ)) :=
      (isPolytope_empty_and_singleton n).2 y₀
    rw [hDeqSingleton]
    exact hSingletonPoly
  · have hDforallNotMem : ∀ y : Fin n → ℝ, y ∉ D := by
      intro y hyD
      exact hDne ⟨y, hyD⟩
    have hDeqEmpty : D = (∅ : Set (Fin n → ℝ)) :=
      Set.eq_empty_iff_forall_notMem.mpr hDforallNotMem
    have hEmptyPoly : IsPolytope ℝ (∅ : Set (Fin n → ℝ)) :=
      (isPolytope_empty_and_singleton n).1
    rw [hDeqEmpty]
    exact hEmptyPoly

end Set
