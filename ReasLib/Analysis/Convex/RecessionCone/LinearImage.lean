/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.RecessionCone.Lineality
import ReasLib.Analysis.Convex.Homogenization.LinearImage
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Closure and recession cones under linear images

For a nonempty convex Euclidean set, closure commutes with a linear image
when every recession direction of the closure in the kernel is a lineality
direction. Under the same condition the recession cone of the image of the
closure is the image of its recession cone. In particular, a closed convex
set has closed image if the kernel contains only the zero recession
direction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

open scoped Pointwise Topology

/-- Zero witnesses that the lineality space of a closure meets the kernel of any linear map. -/
private lemma lineality_inter_kernel_nonempty
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    (Set.linealitySpace (closure C) ∩ (LinearMap.ker A : Set _)).Nonempty := by
  have hrec : (0 : EuclideanSpace Real (Fin n)) ∈ Set.rayRecessionCone ℝ (closure C) :=
    Set.zero_mem_rayRecessionCone
  exact ⟨0, ⟨by simpa using hrec, hrec⟩, by simp⟩

/-- Kernel intersection of the recession cone equals the kernel intersection of the
lineality space under the kernel-lineality hypothesis. -/
private lemma recessionCone_inter_kernel_eq_lineality_inter_kernel
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C)) :
    Set.rayRecessionCone ℝ (closure C) ∩ (LinearMap.ker A : Set _) =
      Set.linealitySpace (closure C) ∩ (LinearMap.ker A : Set _) := by
  ext z
  constructor
  · intro hz
    rcases hz with ⟨hzrec, hzker⟩
    have hAz : A z = 0 := by
      simpa using hzker
    by_cases hz0 : z = 0
    · subst hz0
      have hrec : (0 : EuclideanSpace Real (Fin n)) ∈ Set.rayRecessionCone ℝ (closure C) :=
        Set.zero_mem_rayRecessionCone
      exact ⟨⟨by simpa using hrec, hrec⟩, by simp⟩
    · have hlin : z ∈ Set.linealitySpace (closure C) := hlineal z hz0 hzrec hAz
      exact ⟨hlin, hzker⟩
  · intro hz
    rcases hz with ⟨hzlin, hzker⟩
    have hzlin' :
        z ∈ (-Set.rayRecessionCone ℝ (closure C)) ∩ Set.rayRecessionCone ℝ (closure C) := by
      simpa [Set.linealitySpace] using hzlin
    exact ⟨hzlin'.2, hzker⟩

/-- Projecting along `lin(closure C) ∩ ker A` preserves the image of `closure C`. -/
private lemma image_closure_eq_image_orthogonal_inter
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : Set.Nonempty C) (hCconv : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (L0 : Submodule Real (EuclideanSpace Real (Fin n)))
    (hL0 : (L0 : Set _) = Set.linealitySpace (closure C)) :
    let L : Submodule Real (EuclideanSpace Real (Fin n)) := L0 ⊓ LinearMap.ker A
    A '' closure C = A '' ((Lᗮ : Set _) ∩ closure C) := by
  classical
  let L : Submodule Real (EuclideanSpace Real (Fin n)) := L0 ⊓ LinearMap.ker A
  have hCne' : (closure C).Nonempty := hCne.closure
  have hCconv' : Convex Real (closure C) := hCconv.closure
  have hlineality_eq :
      Set.linealitySpace (closure C) =
        {y | Set.image (fun x => x + y) (closure C) = closure C} := by
    simpa [Set.linealitySpace] using
      (linealitySpace_eq_translation (C := closure C) hCne' hCconv')
  have hLsubset : (L : Set _) ⊆ Set.linealitySpace (closure C) := by
    intro z hz
    have hz' : z ∈ (L0 : Set _) := (Submodule.mem_inf.mp hz).1
    simpa [hL0] using hz'
  have hLker : L ≤ LinearMap.ker A := by
    intro z hz
    exact (Submodule.mem_inf.mp hz).2
  have hsubset_image :
      A '' ((Lᗮ : Set _) ∩ closure C) ⊆ A '' closure C := by
    exact Set.image_mono (by intro z hz; exact hz.2)
  have hsubset_image' : A '' closure C ⊆ A '' ((Lᗮ : Set _) ∩ closure C) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hproj_mem : L.starProjection x ∈ L := by
      exact Submodule.starProjection_apply_mem (U := L) (x := x)
    have hproj_neg_mem : -L.starProjection x ∈ L := L.neg_mem hproj_mem
    have hproj_lineal : -L.starProjection x ∈ Set.linealitySpace (closure C) :=
      hLsubset hproj_neg_mem
    have htrans :
        Set.image (fun z => z + (-L.starProjection x)) (closure C) = closure C := by
      have hmem :
          -L.starProjection x ∈
            {y | Set.image (fun z => z + y) (closure C) = closure C} := by
        simpa [hlineality_eq] using hproj_lineal
      exact hmem
    have hxcl : x - L.starProjection x ∈ closure C := by
      have hxmem :
          x + (-L.starProjection x) ∈
            Set.image (fun z => z + (-L.starProjection x)) (closure C) := by
        exact ⟨x, hx, rfl⟩
      have hxmem' : x + (-L.starProjection x) ∈ closure C := by
        simpa [htrans] using hxmem
      simpa [sub_eq_add_neg] using hxmem'
    have hxperp : x - L.starProjection x ∈ Lᗮ := by
      exact Submodule.sub_starProjection_mem_orthogonal (K := L) (v := x)
    have hAproj : A (L.starProjection x) = 0 := by
      have hker_mem : L.starProjection x ∈ LinearMap.ker A := hLker hproj_mem
      simpa using hker_mem
    have hAeq : A (x - L.starProjection x) = A x := by
      simp [sub_eq_add_neg, hAproj]
    refine ⟨x - L.starProjection x, ?_, hAeq⟩
    exact ⟨hxperp, hxcl⟩
  have hEq : A '' closure C = A '' ((Lᗮ : Set _) ∩ closure C) :=
    Set.Subset.antisymm hsubset_image' hsubset_image
  simpa [L] using hEq

/-- Orthogonal slices of a convex closure cut out by closed balls around a point in the
closure of the image are nonempty, closed, and bounded under the kernel-lineality condition. -/
private lemma orthogonal_closedBall_slice_nonempty_closed_bounded
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : Set.Nonempty C) (hCconv : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (L0 : Submodule Real (EuclideanSpace Real (Fin n)))
    (hL0 : (L0 : Set _) = Set.linealitySpace (closure C))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C))
    {y : EuclideanSpace Real (Fin m)} (hy : y ∈ closure (A '' C))
    {ε : ℝ} (hε : 0 < ε) :
    let L : Submodule Real (EuclideanSpace Real (Fin n)) := L0 ⊓ LinearMap.ker A
    let Dε : Set (EuclideanSpace Real (Fin n)) := A ⁻¹' Metric.closedBall y ε
    let Cε : Set (EuclideanSpace Real (Fin n)) := ((Lᗮ : Set _) ∩ closure C) ∩ Dε
    Cε.Nonempty ∧ IsClosed Cε ∧ Bornology.IsBounded Cε := by
  classical
  intro L Dε Cε
  have himage : A '' closure C = A '' ((Lᗮ : Set _) ∩ closure C) := by
    simpa [L] using
      (image_closure_eq_image_orthogonal_inter (hCne := hCne) (hCconv := hCconv) A L0 hL0)
  have hsubset : A '' C ⊆ A '' ((Lᗮ : Set _) ∩ closure C) := by
    intro y hy
    have : y ∈ A '' closure C := by
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, subset_closure hx, rfl⟩
    simpa [himage] using this
  have hy' : y ∈ closure (A '' ((Lᗮ : Set _) ∩ closure C)) :=
    (closure_mono hsubset) hy
  obtain ⟨x, hx, hdist⟩ :=
    (Metric.mem_closure_iff.mp hy') ε hε
  rcases hx with ⟨x, hx, rfl⟩
  have hxD : x ∈ Dε := by
    have hxball : A x ∈ Metric.closedBall y ε := by
      simpa [Metric.mem_closedBall, dist_comm] using (le_of_lt hdist)
    simpa [Dε] using hxball
  have hCeps_ne : Cε.Nonempty := ⟨x, ⟨hx, hxD⟩⟩
  have hLclosed : IsClosed (Lᗮ : Set (EuclideanSpace Real (Fin n))) :=
    Submodule.closed_of_finiteDimensional (Lᗮ)
  have hCclosed : IsClosed (closure C) := isClosed_closure
  have hDclosed : IsClosed Dε := by
    have hclosed : IsClosed (Metric.closedBall y ε) := Metric.isClosed_closedBall
    simpa [Dε] using hclosed.preimage A.continuous_of_finiteDimensional
  have hCeps_closed : IsClosed Cε :=
    (hLclosed.inter hCclosed).inter hDclosed
  have hLconv : Convex Real (Lᗮ : Set (EuclideanSpace Real (Fin n))) :=
    Submodule.convex _
  have hCconv' : Convex Real (closure C) := hCconv.closure
  have hDconv : Convex Real Dε := by
    have hconv : Convex Real (Metric.closedBall y ε) := convex_closedBall y ε
    simpa [Dε] using hconv.linear_preimage A
  have hCeps_conv : Convex Real Cε :=
    (hLconv.inter hCconv').inter hDconv
  have hDne : Dε.Nonempty := by
    rcases hCeps_ne with ⟨x, hx⟩
    exact ⟨x, hx.2⟩
  have hCDne : (closure C ∩ Dε).Nonempty := by
    rcases hCeps_ne with ⟨x, hx⟩
    exact ⟨x, hx.1.2, hx.2⟩
  have hrec_ball : Set.rayRecessionCone ℝ (Metric.closedBall y ε) = {0} := by
    have hball_ne : (Metric.closedBall y ε).Nonempty := by
      refine ⟨y, ?_⟩
      have : (0 : ℝ) ≤ ε := le_of_lt hε
      simpa [Metric.mem_closedBall] using this
    have hball_closed : IsClosed (Metric.closedBall y ε) := Metric.isClosed_closedBall
    have hball_conv : Convex Real (Metric.closedBall y ε) := convex_closedBall y ε
    have hball_bdd : Bornology.IsBounded (Metric.closedBall y ε) := Metric.isBounded_closedBall
    exact
      (bounded_iff_recessionCone_eq_singleton_zero (C := Metric.closedBall y ε)
          hball_ne hball_closed hball_conv).1 hball_bdd
  have hrec_D : Set.rayRecessionCone ℝ Dε = (LinearMap.ker A : Set _) := by
    have hrec :
        Set.rayRecessionCone ℝ Dε = A ⁻¹' Set.rayRecessionCone ℝ (Metric.closedBall y ε) := by
      simpa only [Dε] using
        (recessionCone_preimage_linearMap (A := A) (C := Metric.closedBall y ε)
          Metric.isClosed_closedBall (convex_closedBall y ε) (by simpa [Dε] using hDne))
    simpa [hrec_ball] using! hrec
  have hrecCeps :
      Set.rayRecessionCone ℝ Cε =
        (Lᗮ : Set _) ∩ (Set.rayRecessionCone ℝ (closure C) ∩ (LinearMap.ker A : Set _)) := by
    have hrec1 :
        Set.rayRecessionCone ℝ Cε =
          Set.rayRecessionCone ℝ (Lᗮ : Set _) ∩ Set.rayRecessionCone ℝ (closure C ∩ Dε) := by
      have hABne : ((Lᗮ : Set _) ∩ (closure C ∩ Dε)).Nonempty := by
        simpa [Cε, Set.inter_assoc] using hCeps_ne
      simpa only [Cε, Set.inter_assoc] using
        (recessionCone_inter_eq (A := (Lᗮ : Set _)) (B := closure C ∩ Dε)
          hLclosed (hCclosed.inter hDclosed) hLconv (hCconv'.inter hDconv) hABne)
    have hrec2 :
        Set.rayRecessionCone ℝ (closure C ∩ Dε) =
          Set.rayRecessionCone ℝ (closure C) ∩ Set.rayRecessionCone ℝ Dε := by
      exact
        recessionCone_inter_eq (A := closure C) (B := Dε)
          hCclosed hDclosed hCconv' hDconv hCDne
    calc
      Set.rayRecessionCone ℝ Cε
          = Set.rayRecessionCone ℝ (Lᗮ : Set _) ∩ Set.rayRecessionCone ℝ (closure C ∩ Dε) := hrec1
      _ = (Lᗮ : Set _) ∩ (Set.rayRecessionCone ℝ (closure C) ∩ Set.rayRecessionCone ℝ Dε) := by
            simp [hrec2, Submodule.rayRecessionCone_coe]
      _ = (Lᗮ : Set _) ∩ (Set.rayRecessionCone ℝ (closure C) ∩ (LinearMap.ker A : Set _)) := by
            simp [hrec_D]
  have hrecKer :
      Set.rayRecessionCone ℝ (closure C) ∩ (LinearMap.ker A : Set _) =
        Set.linealitySpace (closure C) ∩ (LinearMap.ker A : Set _) :=
    recessionCone_inter_kernel_eq_lineality_inter_kernel (A := A) hlineal
  have hLset :
      (L : Set (EuclideanSpace Real (Fin n))) =
        Set.linealitySpace (closure C) ∩ (LinearMap.ker A : Set _) := by
    ext x
    constructor
    · intro hx
      have hx' := Submodule.mem_inf.mp hx
      have hxL0 : x ∈ (L0 : Set _) := hx'.1
      have hxker : x ∈ (LinearMap.ker A : Set _) := hx'.2
      exact ⟨by simpa [hL0] using hxL0, hxker⟩
    · intro hx
      have hxL0 : x ∈ (L0 : Set _) := by simpa [hL0] using hx.1
      exact Submodule.mem_inf.mpr ⟨hxL0, hx.2⟩
  have hrecCeps' : Set.rayRecessionCone ℝ Cε = (Lᗮ : Set _) ∩ (L : Set _) := by
    simpa [hrecKer, hLset] using hrecCeps
  have horth :
      (Lᗮ : Set _) ∩ (L : Set _) =
        ({0} : Set (EuclideanSpace Real (Fin n))) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ (L ⊓ Lᗮ : Submodule Real (EuclideanSpace Real (Fin n))) :=
        Submodule.mem_inf.mpr ⟨by simpa using hx.2, by simpa using hx.1⟩
      have hbot : (L ⊓ Lᗮ : Submodule Real (EuclideanSpace Real (Fin n))) = ⊥ := by
        simpa using (Submodule.inf_orthogonal_eq_bot (K := L))
      have : x ∈ (⊥ : Submodule Real (EuclideanSpace Real (Fin n))) := by
        simpa [hbot] using hx'
      simpa using this
    · intro hx
      subst hx
      simp
  have hrecCeps_zero : Set.rayRecessionCone ℝ Cε = {0} := by
    simpa [horth] using hrecCeps'
  have hCeps_bdd : Bornology.IsBounded Cε :=
    (bounded_iff_recessionCone_eq_singleton_zero (C := Cε)
      hCeps_ne hCeps_closed hCeps_conv).2 hrecCeps_zero
  exact ⟨hCeps_ne, hCeps_closed, hCeps_bdd⟩

/-- For a nonempty convex Euclidean set, closure commutes with a linear image if every
nonzero recession direction of the closure in the kernel is a lineality direction. -/
lemma closure_image_eq_image_closure_of_kernel_lineality
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : Set.Nonempty C) (hCconv : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C)) :
    closure (A '' C) = A '' closure C := by
  classical
  have hsubset :
      A '' closure C ⊆ closure (A '' C) :=
    image_closure_subset_closure_image_linearMap n m C A
  have hsubset' : closure (A '' C) ⊆ A '' closure C := by
    rcases linealitySpace_isSubmodule (C := closure C)
        (hCconv := hCconv.closure) with ⟨L0, hL0⟩
    intro y hy
    let L : Submodule Real (EuclideanSpace Real (Fin n)) := L0 ⊓ LinearMap.ker A
    let Dε : ℝ → Set (EuclideanSpace Real (Fin n)) := fun ε => A ⁻¹' Metric.closedBall y ε
    let Cε : ℝ → Set (EuclideanSpace Real (Fin n)) :=
      fun ε => ((Lᗮ : Set _) ∩ closure C) ∩ Dε ε
    have hCeps :
        ∀ ε > 0, (Cε ε).Nonempty ∧ IsClosed (Cε ε) ∧ Bornology.IsBounded (Cε ε) := by
      intro ε hε
      simpa [L, Dε, Cε] using
        (orthogonal_closedBall_slice_nonempty_closed_bounded (hCne := hCne) (hCconv := hCconv) A L0 hL0 hlineal
          (y := y) hy (ε := ε) hε)
    let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let t : ℕ → Set (EuclideanSpace Real (Fin n)) := fun k => Cε (eps k)
    have hpos : ∀ k, 0 < eps k := by
      intro k
      have hk : 0 < (k : ℝ) + 1 := by linarith
      simpa [eps] using (one_div_pos.mpr hk)
    have htn : ∀ k, (t k).Nonempty := by
      intro k
      simpa [t] using (hCeps (eps k) (hpos k)).1
    have htclosed : ∀ k, IsClosed (t k) := by
      intro k
      simpa [t] using (hCeps (eps k) (hpos k)).2.1
    have htbdd : ∀ k, Bornology.IsBounded (t k) := by
      intro k
      simpa [t] using (hCeps (eps k) (hpos k)).2.2
    have hcompact0 : IsCompact (t 0) := by
      exact Metric.isCompact_of_isClosed_isBounded (htclosed 0) (htbdd 0)
    have hmono : ∀ k, t (k + 1) ⊆ t k := by
      intro k x hx
      have hle : eps (k + 1) ≤ eps k := by
        dsimp [eps]
        have hk : 0 < (k : ℝ) + 1 := by linarith
        have hk' : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1 := by linarith
        have hle' :
            1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le hk hk'
        simpa [one_div, Nat.cast_add, Nat.cast_one, add_assoc] using hle'
      have hx' : x ∈ Cε (eps (k + 1)) := by simpa [t] using hx
      have hxD : x ∈ Dε (eps (k + 1)) := hx'.2
      have hxball : A x ∈ Metric.closedBall y (eps (k + 1)) := by
        simpa [Dε] using hxD
      have hxball' : A x ∈ Metric.closedBall y (eps k) := by
        have hxball' : dist (A x) y ≤ eps (k + 1) := by
          simpa [Metric.mem_closedBall] using hxball
        have hxball'' : dist (A x) y ≤ eps k := le_trans hxball' hle
        simpa [Metric.mem_closedBall] using hxball''
      have hxD' : x ∈ Dε (eps k) := by
        simpa [Dε] using hxball'
      exact ⟨hx'.1, hxD'⟩
    have hinter : (⋂ k, t k).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hmono htn hcompact0
        htclosed
    rcases hinter with ⟨x, hx⟩
    have hx0 : x ∈ t 0 := by
      exact (Set.mem_iInter.mp hx 0)
    have hxC : x ∈ closure C := by
      have hx' : x ∈ (Lᗮ : Set _) ∩ closure C := hx0.1
      exact hx'.2
    have hdist : ∀ k, dist (A x) y ≤ eps k := by
      intro k
      have hxk : x ∈ t k := by
        exact (Set.mem_iInter.mp hx k)
      have hxD : x ∈ Dε (eps k) := hxk.2
      have hxball : A x ∈ Metric.closedBall y (eps k) := by
        simpa [Dε] using hxD
      simpa [Metric.mem_closedBall] using hxball
    have hdist_le0 : dist (A x) y ≤ 0 := by
      have hlim :
          Filter.Tendsto eps Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa [eps] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)))
      exact
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hdist)
    have hdist_eq : dist (A x) y = 0 :=
      le_antisymm hdist_le0 dist_nonneg
    have hxy : A x = y := by
      simpa using (dist_eq_zero.mp hdist_eq)
    exact ⟨x, hxC, hxy⟩
  exact Set.Subset.antisymm hsubset' hsubset

namespace LinearMap

open EuclideanSpace

/-- For a nonempty convex Euclidean set, the recession cone of the image of its closure
is the image of the recession cone of its closure if every nonzero recession direction
of the closure in the kernel is a lineality direction. -/
theorem recessionCone_image_closure_of_kernel_lineality
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : Set.Nonempty C) (hCconv : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C)) :
    Set.rayRecessionCone ℝ (A '' closure C) = A '' Set.rayRecessionCone ℝ (closure C) := by
  classical
  let Cbar : Set (EuclideanSpace Real (Fin n)) := closure C
  have hCbar_ne : Cbar.Nonempty := by
    simpa [Cbar] using hCne.closure
  have hCbar_closed : IsClosed Cbar := by simp [Cbar]
  have hCbar_conv : Convex ℝ Cbar := hCconv.closure
  have hAconv : Convex Real (A '' Cbar) := hCbar_conv.linear_image A
  have hlineal' :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure Cbar) → A z = 0 →
        z ∈ Set.linealitySpace (closure Cbar) := by
    simpa [Cbar] using hlineal
  have hAclosed : IsClosed (A '' Cbar) := by
    have hcl' :
        closure (A '' Cbar) = A '' Cbar := by
      simpa [Cbar] using
        (closure_image_eq_image_closure_of_kernel_lineality
          (hCne := hCbar_ne) (hCconv := hCbar_conv) A hlineal')
    exact (closure_eq_iff_isClosed).1 hcl'
  let K : Set (EuclideanSpace ℝ (Fin (1 + n))) := heightOneCone Cbar
  let K' : Set (EuclideanSpace ℝ (Fin (1 + m))) := heightOneCone (A '' Cbar)
  let B := A.heightLift
  have hBK : B '' K = K' := A.image_heightOneCone hCbar_conv
  have hlinealK :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure K) → B z = 0 →
        z ∈ Set.linealitySpace (closure K) :=
    A.heightOneCone_kernel_lineality hCne hCconv hlineal
  have hKconv : Convex ℝ K := (heightOneCone Cbar).convex
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hCbar_ne
    refine ⟨liftHeightOne x, ConvexCone.subset_hull ?_⟩
    exact ⟨headCoord_liftHeightOne x, by rwa [tailCoords_liftHeightOne]⟩
  have hclK :
      closure (B '' K) = B '' closure K := by
    exact
      (closure_image_eq_image_closure_of_kernel_lineality (C := K) (hCne := hKne)
          (hCconv := hKconv) B hlinealK)
  have hclK' : closure K' = B '' closure K := by
    simpa [hBK] using hclK
  have hclosureK :
      closure K =
        K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} :=
    closure_cone_eq_union_recession hCbar_ne hCbar_closed hCbar_conv
  have hclosureK' :
      closure K' =
        K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} :=
    closure_cone_eq_union_recession (hCbar_ne.image A) hAclosed hAconv
  have hBboundary :
      B '' {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} =
        {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with ⟨hv0, hvrec⟩
      have hfirst : headCoord (B v) = 0 := by simpa [hv0] using (A.heightLift_apply_coords v).1
      have htail : tailCoords (B v) ∈ A '' Set.rayRecessionCone ℝ Cbar := by
        refine ⟨tailCoords v, hvrec, ?_⟩
        simpa using (A.heightLift_apply_coords v).2.symm
      exact ⟨hfirst, htail⟩
    · rintro ⟨hfirst, htail⟩
      rcases htail with ⟨z, hzrec, hztail⟩
      let y0 : EuclideanSpace Real (Fin 1) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
      let append₁ :
          EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
            EuclideanSpace Real (Fin (1 + n)) :=
        fun y z =>
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
            ((Fin.appendIsometry 1 n)
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
               (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
      let v : EuclideanSpace Real (Fin (1 + n)) := append₁ y0 z
      have hfirst_tail_v : headCoord v = 0 ∧ tailCoords v = z := by
        have h :=
          (first_tail_append (n := n) (y := y0) (z := z))
        simpa [headCoord, tailCoords, append₁, v, y0] using h
      have hv :
          v ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
        exact ⟨hfirst_tail_v.1, by simpa [hfirst_tail_v.2] using hzrec⟩
      have hBw : B v = w := by
        have hfirst_Bv : headCoord (B v) = headCoord w := by
          exact ((A.heightLift_apply_coords v).1.trans hfirst_tail_v.1).trans hfirst.symm
        have htail_Bv : tailCoords (B v) = tailCoords w := by
          have htail_Bv' : tailCoords (B v) = A z := by
            simpa [hfirst_tail_v.2] using (A.heightLift_apply_coords v).2
          exact htail_Bv'.trans hztail
        exact eq_of_headCoord_tailCoords_eq m _ _ hfirst_Bv htail_Bv
      exact ⟨v, hv, hBw⟩
  have hBclosure :
      B '' closure K =
        K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
    calc
      B '' closure K =
          B '' (K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar}) := by
            simp [hclosureK]
      _ =
          B '' K ∪ B '' {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
            simp [Set.image_union]
      _ = K' ∪ B '' {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
            simp [hBK]
      _ = K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
            simp [hBboundary]
  have hUnionEq :
      K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} =
        K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
    calc
      K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} =
          closure K' := by
            symm
            exact hclosureK'
      _ = B '' closure K := hclK'
      _ = K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := hBclosure
  have hUeq :
      {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} =
        {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
    ext w
    constructor
    · intro hw
      have hw' : w ∈ K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
        have : w ∈
            K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} := by
          exact Or.inr hw
        simpa [hUnionEq] using this
      rcases hw with ⟨hfirst0, htail⟩
      rcases hw' with hwK | hwU
      · have hmemK' :
            ∀ v, v ∈ K' → 0 < headCoord v ∧ tailCoords v ∈ (headCoord v) • (A '' Cbar) := by
          have hAconv' : Convex Real (A '' Cbar) := hCbar_conv.linear_image A
          intro v hv
          exact
            (mem_K_iff_first_tail (n := m) (C := A '' Cbar) hAconv' v).1 hv
        exact ((hmemK' w hwK).1.ne' hfirst0).elim
      · exact hwU
    · intro hw
      have hw' :
          w ∈ K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} := by
        have : w ∈
            K' ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
          exact Or.inr hw
        simpa [hUnionEq] using this
      rcases hw with ⟨hfirst0, htail⟩
      rcases hw' with hwK | hwU
      · have hmemK' :
            ∀ v, v ∈ K' → 0 < headCoord v ∧ tailCoords v ∈ (headCoord v) • (A '' Cbar) := by
          have hAconv' : Convex Real (A '' Cbar) := hCbar_conv.linear_image A
          intro v hv
          exact
            (mem_K_iff_first_tail (n := m) (C := A '' Cbar) hAconv' v).1 hv
        exact ((hmemK' w hwK).1.ne' hfirst0).elim
      · exact hwU
  ext y
  constructor
  · intro hy
    let y0 : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
    let append₂ :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin m) →
          EuclideanSpace Real (Fin (1 + m)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + m))).symm
          ((Fin.appendIsometry 1 m)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) z))
    let w : EuclideanSpace Real (Fin (1 + m)) := append₂ y0 y
    have hfirst_tail_w : headCoord w = 0 ∧ tailCoords w = y := by
      have h :=
        (first_tail_append (n := m) (y := y0) (z := y))
      simpa [headCoord, tailCoords, append₂, w, y0] using h
    have hwU :
        w ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} := by
      exact ⟨hfirst_tail_w.1, by simpa [hfirst_tail_w.2] using hy⟩
    have hwU' :
        w ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
      simpa [hUeq] using hwU
    simpa [hfirst_tail_w.2] using hwU'.2
  · intro hy
    let y0 : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
    let append₂ :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin m) →
          EuclideanSpace Real (Fin (1 + m)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + m))).symm
          ((Fin.appendIsometry 1 m)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) z))
    let w : EuclideanSpace Real (Fin (1 + m)) := append₂ y0 y
    have hfirst_tail_w : headCoord w = 0 ∧ tailCoords w = y := by
      have h :=
        (first_tail_append (n := m) (y := y0) (z := y))
      simpa [headCoord, tailCoords, append₂, w, y0] using h
    have hwU :
        w ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ A '' Set.rayRecessionCone ℝ Cbar} := by
      exact ⟨hfirst_tail_w.1, by simpa [hfirst_tail_w.2] using hy⟩
    have hwU' :
        w ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (A '' Cbar)} := by
      simpa [hUeq] using hwU
    simpa [hfirst_tail_w.2] using hwU'.2

/-- For a nonempty convex Euclidean set, if every nonzero recession direction of its
closure in the kernel is a lineality direction, then closure commutes with the linear
image, and the recession cone of the image of the closure is the image of its recession
cone. In particular, the image is closed when the set is closed and the only recession
direction in the kernel is zero. -/
theorem closure_recessionCone_image_of_kernel_lineality
    {n m : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : Set.Nonempty C) (hCconv : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C)) :
    closure (A '' C) = A '' closure C ∧
      Set.rayRecessionCone ℝ (A '' closure C) = A '' Set.rayRecessionCone ℝ (closure C) ∧
      (IsClosed C →
        (∀ z, z ∈ Set.rayRecessionCone ℝ C → A z = 0 → z = 0) →
        IsClosed (A '' C)) := by
  have hcl := _root_.closure_image_eq_image_closure_of_kernel_lineality hCne hCconv A hlineal
  refine ⟨hcl, A.recessionCone_image_closure_of_kernel_lineality hCne hCconv hlineal, ?_⟩
  intro hCclosed _
  exact closure_eq_iff_isClosed.mp (by simpa only [hCclosed.closure_eq] using hcl)

end LinearMap
