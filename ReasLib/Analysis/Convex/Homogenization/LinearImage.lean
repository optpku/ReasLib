/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Homogenization.Recession
public import ReasLib.Analysis.Convex.RecessionCone.Lineality
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp

/-!
# Linear images of height-one cones

`LinearMap.heightLift` extends a linear map of Euclidean spaces by preserving
the height coordinate and applying the map to the remaining coordinates. For
convex `C`, the lifted map sends the height-one cone of `C` onto the height-one
cone of its image.

If every nonzero recession direction of `closure C` in the original map's
kernel belongs to the lineality space, the analogous kernel condition holds
for the lifted map on the closure of the height-one cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

noncomputable section

open EuclideanSpace
open scoped Pointwise

namespace LinearMap

/-- Lift a linear map of Euclidean spaces to a map that preserves height and
acts by `A` on the tail, using the linear parts of the append equivalences. -/
@[expose] def heightLift {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (1 + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + m)) :=
  let lift :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) :=
    (LinearMap.fst (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))
          (M₂ := EuclideanSpace ℝ (Fin n))).prod
      (A.comp (LinearMap.snd (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))
        (M₂ := EuclideanSpace ℝ (Fin n))))
  (appendAffineEquiv 1 m).linear.toLinearMap.comp
    (lift.comp (appendAffineEquiv 1 n).symm.linear.toLinearMap)

/-- The lifted linear map preserves the first coordinate and applies `A` to the tail. -/
lemma heightLift_apply_coords {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ v, headCoord (A.heightLift v) = headCoord v ∧
      tailCoords (A.heightLift v) = A (tailCoords v) := by
  intro v
  let e1 : (EuclideanSpace Real (Fin 1) × EuclideanSpace Real (Fin n)) ≃ₗ[Real]
      EuclideanSpace Real (Fin (1 + n)) := (appendAffineEquiv 1 n).linear
  let e2 : (EuclideanSpace Real (Fin 1) × EuclideanSpace Real (Fin m)) ≃ₗ[Real]
      EuclideanSpace Real (Fin (1 + m)) := (appendAffineEquiv 1 m).linear
  let yz := e1.symm v
  let y : EuclideanSpace Real (Fin 1) := yz.1
  let z : EuclideanSpace Real (Fin n) := yz.2
  have hfun1 : ∀ x, appendAffineEquiv 1 n x = e1 x := by
    intro x
    simpa [e1] using
      congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv 1 n)
  have hfun2 : ∀ x, appendAffineEquiv 1 m x = e2 x := by
    intro x
    simpa [e2] using
      congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv 1 m)
  have hv : appendAffineEquiv 1 n (y, z) = v := by
    have : e1 (y, z) = v := by
      simp [y, z, yz]
    simpa [hfun1 (y, z)] using this
  let append₁ :
      EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
        EuclideanSpace Real (Fin (1 + n)) :=
    fun y z =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
        ((Fin.appendIsometry 1 n)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
  let append₂ :
      EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin m) →
        EuclideanSpace Real (Fin (1 + m)) :=
    fun y z =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + m))).symm
        ((Fin.appendIsometry 1 m)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) z))
  have hv_append : append₁ y z = v := by
    simpa [append₁, appendAffineEquiv_apply] using hv
  have hB' : A.heightLift v = e2 (y, A z) := by
    simp [heightLift, e1, e2, y, z, yz]
  have hB : A.heightLift v = appendAffineEquiv 1 m (y, A z) := by
    simpa [hfun2 (y, A z)] using hB'
  have hB_append : append₂ y (A z) = A.heightLift v := by
    simpa [append₂, appendAffineEquiv_apply] using hB.symm
  have hfirst_tail_v :
      headCoord v = (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) y) 0 ∧ tailCoords v = z := by
    have h :=
      (first_tail_append (n := n) (y := y) (z := z))
    simpa [headCoord, tailCoords, append₁, hv_append] using h
  have hfirst_tail_B :
      headCoord (A.heightLift v) = (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) y) 0 ∧
        tailCoords (A.heightLift v) = A z := by
    have h :=
      (first_tail_append (n := m) (y := y) (z := A z))
    simpa [headCoord, tailCoords, append₂, hB_append] using h
  refine ⟨?_, ?_⟩
  · simpa [hfirst_tail_v.1] using hfirst_tail_B.1
  · simpa [hfirst_tail_v.2] using hfirst_tail_B.2

/-- For a convex set `C`, the height-preserving lift sends the height-one cone
over `C` onto the height-one cone over `A '' C`. -/
lemma image_heightOneCone {n m : Nat} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCconv : Convex ℝ C)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    A.heightLift '' (heightOneCone C : Set _) = (heightOneCone (A '' C) : Set _) := by
  classical
  have hmemK (v : EuclideanSpace ℝ (Fin (1 + n))) :
      v ∈ (heightOneCone C : Set _) ↔ 0 < headCoord v ∧ tailCoords v ∈ headCoord v • C :=
    mem_K_iff_first_tail n C hCconv v
  have hmemK' (v : EuclideanSpace ℝ (Fin (1 + m))) :
      v ∈ (heightOneCone (A '' C) : Set _) ↔
        0 < headCoord v ∧ tailCoords v ∈ headCoord v • (A '' C) :=
    mem_K_iff_first_tail m (A '' C) (hCconv.linear_image A) v
  apply Set.Subset.antisymm
  · intro w hw
    rcases hw with ⟨v, hvK, rfl⟩
    rcases (hmemK v).1 hvK with ⟨hpos, htail⟩
    rcases htail with ⟨x, hxC, htail_eq⟩
    have hfirst : 0 < headCoord (A.heightLift v) := by simpa [(A.heightLift_apply_coords v).1] using hpos
    have htail' :
        tailCoords (A.heightLift v) ∈ (headCoord (A.heightLift v)) • (A '' C) := by
      have hAx : A x ∈ A '' C := ⟨x, hxC, rfl⟩
      have htail_eq' :
          tailCoords (A.heightLift v) = (headCoord (A.heightLift v)) • A x := by
        calc
          tailCoords (A.heightLift v) = A (tailCoords v) := (A.heightLift_apply_coords v).2
          _ = A ((headCoord v) • x) := by simp [htail_eq]
          _ = (headCoord v) • A x := by simp
          _ = (headCoord (A.heightLift v)) • A x := by simp [(A.heightLift_apply_coords v).1]
      exact ⟨A x, hAx, htail_eq'.symm⟩
    exact (hmemK' (A.heightLift v)).2 ⟨hfirst, htail'⟩
  · intro w hw
    rcases (hmemK' w).1 hw with ⟨hpos, htail⟩
    rcases htail with ⟨y, hyC, htail_eq⟩
    rcases hyC with ⟨x, hxC, rfl⟩
    let append₁ :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
          EuclideanSpace Real (Fin (1 + n)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
          ((Fin.appendIsometry 1 n)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
    let y0 : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => headCoord w)
    let v : EuclideanSpace Real (Fin (1 + n)) := append₁ y0 ((headCoord w) • x)
    have hvK :
        v ∈ (heightOneCone C : Set _) := by
      have hfirst_tail_v :
          headCoord v = headCoord w ∧ tailCoords v = (headCoord w) • x := by
        have h :=
          (first_tail_append (n := n) (y := y0) (z := (headCoord w) • x))
        simpa [headCoord, tailCoords, append₁, v, y0] using h
      have hfirst_pos : 0 < headCoord v := by simpa [hfirst_tail_v.1] using hpos
      have htail_mem : tailCoords v ∈ (headCoord v) • C := by
        refine ⟨x, hxC, ?_⟩
        simp [hfirst_tail_v.1, hfirst_tail_v.2]
      exact (hmemK v).2 ⟨hfirst_pos, htail_mem⟩
    have hfirst_tail_v :
        headCoord v = headCoord w ∧ tailCoords v = (headCoord w) • x := by
      have h :=
        (first_tail_append (n := n) (y := y0) (z := (headCoord w) • x))
      simpa [headCoord, tailCoords, append₁, v, y0] using h
    have hBw : A.heightLift v = w := by
      have hfirst_Bv :
          headCoord (A.heightLift v) = headCoord w := by
        simpa [hfirst_tail_v.1] using (A.heightLift_apply_coords v).1
      have htail_Bv :
          tailCoords (A.heightLift v) = tailCoords w := by
        have htail_Bv' :
          tailCoords (A.heightLift v) = (headCoord w) • A x := by
          calc
            tailCoords (A.heightLift v) = A (tailCoords v) := (A.heightLift_apply_coords v).2
            _ = A ((headCoord w) • x) := by simp [hfirst_tail_v.2]
            _ = (headCoord w) • A x := by simp
        simpa [htail_eq] using htail_Bv'
      exact eq_of_headCoord_tailCoords_eq m _ _ hfirst_Bv htail_Bv
    exact ⟨v, hvK, hBw⟩

/-- If the nonzero recession directions of `closure C` annihilated by `A` are
lineality directions, the same holds for the lift on the closed height-one cone
over `closure C`, for nonempty convex `C`. -/
lemma heightOneCone_kernel_lineality {n m : Nat} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → A z = 0 →
        z ∈ Set.linealitySpace (closure C)) :
    ∀ v, v ≠ 0 →
      v ∈ Set.rayRecessionCone ℝ (closure (heightOneCone (closure C) : Set _)) →
      A.heightLift v = 0 →
      v ∈ Set.linealitySpace (closure (heightOneCone (closure C) : Set _)) := by
  classical
  intro v hv0 hvrec hB0
  let Cbar := closure C
  let K : Set (EuclideanSpace ℝ (Fin (1 + n))) := heightOneCone Cbar
  change v ∈ Set.rayRecessionCone ℝ (closure K) at hvrec
  change v ∈ Set.linealitySpace (closure K)
  have hCbar_closed : IsClosed Cbar := isClosed_closure
  have hCbar_conv : Convex ℝ Cbar := hCconv.closure
  have hCbar_ne : Cbar.Nonempty := hCne.closure
  have hfirst0 : headCoord (0 : EuclideanSpace ℝ (Fin (1 + n))) = 0 := by simp [headCoord]
  have htail0 : tailCoords (0 : EuclideanSpace ℝ (Fin (1 + n))) = 0 := by simp [tailCoords] <;> rfl
  have hfirst : headCoord v = 0 := by
    rw [← (A.heightLift_apply_coords v).1, hB0]
    simp [headCoord]
  have hA : A (tailCoords v) = 0 := by
    rw [← (A.heightLift_apply_coords v).2, hB0]
    simp [tailCoords] <;> rfl
  have hclosureK :
      closure K = K ∪ {w | headCoord w = 0 ∧ tailCoords w ∈ Set.rayRecessionCone ℝ Cbar} :=
    closure_cone_eq_union_recession hCbar_ne hCbar_closed hCbar_conv
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin (1 + n))) ∈ closure K := by
    rw [hclosureK]
    exact Or.inr ⟨hfirst0, by rw [htail0]; exact Set.zero_mem_rayRecessionCone⟩
  have hv_closure : v ∈ closure K := by
    have hv' := Set.mem_rayRecessionCone_iff.mp hvrec hzero_mem 1 zero_le_one
    simpa using hv'
  have htail_rec : tailCoords v ∈ Set.rayRecessionCone ℝ Cbar :=
    tail_mem_recessionCone_of_mem_closure_K_first_zero hCbar_closed hCbar_conv v hv_closure hfirst
  have htail_ne : tailCoords v ≠ 0 := by
    intro htail
    exact hv0 (eq_of_headCoord_tailCoords_eq n v 0 (hfirst.trans hfirst0.symm)
      (htail.trans htail0.symm))
  have htail_lineal : tailCoords v ∈ Set.linealitySpace Cbar :=
    hlineal (tailCoords v) htail_ne htail_rec hA
  have htail_rec_neg : -tailCoords v ∈ Set.rayRecessionCone ℝ Cbar := by
    have hneg : tailCoords v ∈ -Set.rayRecessionCone ℝ Cbar := htail_lineal.1
    simpa using hneg
  have hmemK (w : EuclideanSpace ℝ (Fin (1 + n))) :
      w ∈ K ↔ 0 < headCoord w ∧ tailCoords w ∈ headCoord w • Cbar :=
    mem_K_iff_first_tail n Cbar hCbar_conv w
  have htailMap : ∀ w, tailLinearMap n w = tailCoords w := tail_linearMap_apply n
  have hneg_rec : -v ∈ Set.rayRecessionCone ℝ (closure K) := by
    intro x hx t ht
    have hx' :
        x ∈ K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
      simpa [hclosureK] using hx
    rcases hx' with hxK | hxrec
    · rcases (hmemK x).1 hxK with ⟨hpos, hx_tail⟩
      rcases hx_tail with ⟨c, hcC, htail_eq⟩
      have hne : (headCoord x : ℝ) ≠ 0 := ne_of_gt hpos
      have hnonneg : 0 ≤ t / headCoord x := by
        exact div_nonneg ht (le_of_lt hpos)
      have hshift :
          c + (t / headCoord x) • (-tailCoords v) ∈ Cbar := by
        have hmem := Set.mem_rayRecessionCone_iff.mp htail_rec_neg hcC (t / headCoord x) hnonneg
        simpa using hmem
      have htail_add :
          tailCoords (x + t • (-v)) = tailCoords x + t • (-tailCoords v) := by
        have h' :
            tailLinearMap n (x + t • (-v)) = tailLinearMap n x + t • tailLinearMap n (-v) := by
          simp
        have h'' :
            tailCoords (x + t • (-v)) = tailCoords x + t • tailCoords (-v) := by
          simpa [htailMap] using h'
        have hneg : tailCoords (-v) = -tailCoords v := by
          have hneg' : tailLinearMap n (-v) = -tailLinearMap n v := by simp
          simpa [htailMap] using hneg'
        simpa [hneg] using h''
      have hmul : (headCoord x : ℝ) * (t / headCoord x) = t := by
        field_simp [hne]
      have htail_mem :
          tailCoords (x + t • (-v)) ∈ (headCoord x) • Cbar := by
        refine ⟨c + (t / headCoord x) • (-tailCoords v), hshift, ?_⟩
        symm
        calc
          tailCoords (x + t • (-v))
              = tailCoords x + t • (-tailCoords v) := htail_add
          _ = (headCoord x) • c + t • (-tailCoords v) := by simp [htail_eq]
          _ = (headCoord x) • (c + (t / headCoord x) • (-tailCoords v)) := by
                simp [smul_add, smul_smul, hmul, add_comm]
      have hfirst_add : headCoord (x + t • (-v)) = headCoord x := by
        have hfirst_smul : headCoord (-(t • v)) = t * headCoord (-v) := by
          simp [headCoord]
        have hfirst_neg : headCoord (-v) = -headCoord v := by
          simp [headCoord]
        calc
          headCoord (x + t • (-v)) = headCoord x + headCoord (t • (-v)) := by
            simp [headCoord]
          _ = headCoord x + t * headCoord (-v) := by
            simp [hfirst_smul]
          _ = headCoord x := by
            simp [hfirst, hfirst_neg]
      have hpos' : 0 < headCoord (x + t • (-v)) := by
        rw [hfirst_add]
        exact hpos
      have htail_mem' :
          tailCoords (x + t • (-v)) ∈ (headCoord (x + t • (-v))) • Cbar := by
        rw [hfirst_add]
        exact htail_mem
      have hxK' : x + t • (-v) ∈ K := (hmemK _).2 ⟨hpos', htail_mem'⟩
      exact subset_closure hxK'
    · rcases hxrec with ⟨hx0, hxrec⟩
      have htail_sum :
          tailCoords (x + t • (-v)) ∈ Set.rayRecessionCone ℝ Cbar := by
        have htail_add :
            tailCoords (x + t • (-v)) = tailCoords x + t • (-tailCoords v) := by
          have h' :
              tailLinearMap n (x + t • (-v)) = tailLinearMap n x + t • tailLinearMap n (-v) := by
            simp
          have h'' :
              tailCoords (x + t • (-v)) = tailCoords x + t • tailCoords (-v) := by
            simpa [htailMap] using h'
          have hneg : tailCoords (-v) = -tailCoords v := by
            have hneg' : tailLinearMap n (-v) = -tailLinearMap n v := by simp
            simpa [htailMap] using hneg'
          simpa [hneg] using h''
        rw [htail_add]
        exact (Set.rayRecessionPointedCone ℝ Cbar).add_mem hxrec
          (Set.smul_mem_rayRecessionCone htail_rec_neg ht)
      have hfirst_add : headCoord (x + t • (-v)) = 0 := by
        have hfirst_smul : headCoord (-(t • v)) = t * headCoord (-v) := by
          simp [headCoord]
        have hfirst_neg : headCoord (-v) = -headCoord v := by
          simp [headCoord]
        calc
          headCoord (x + t • (-v)) = headCoord x + headCoord (t • (-v)) := by
            simp [headCoord]
          _ = headCoord x + t * headCoord (-v) := by
            simp [hfirst_smul]
          _ = 0 := by
            simp [hx0, hfirst, hfirst_neg]
      have hmem :
          x + t • (-v) ∈
            {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
        exact ⟨hfirst_add, htail_sum⟩
      have : x + t • (-v) ∈
          K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ Cbar} := by
        exact Or.inr hmem
      simpa [hclosureK] using this
  have hvneg : v ∈ -Set.rayRecessionCone ℝ (closure K) := by
    simpa using hneg_rec
  exact ⟨hvneg, hvrec⟩

end LinearMap
