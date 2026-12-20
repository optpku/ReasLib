/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Cone
public import ReasLib.Analysis.Convex.RecessionCone.LinearImage
public import ReasLib.Analysis.Convex.RecessionCone.Pi
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import ReasLib.Analysis.Convex.RecessionCone.Set
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import ReasLib.Analysis.Convex.RecessionCone.Calculus

/-!
# Recession cones of Minkowski sums

Closure commutes with finite Minkowski sums of nonempty convex sets when every
zero-sum tuple of recession directions of the closures lies componentwise in
the corresponding lineality spaces. Under this condition, the recession cone
of the closed sum is the sum of the recession cones of the closures. The module
also treats sums of convex cones and shows that a difference of nonempty closed
convex sets is closed when they share only the zero recession direction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 9 and 11.
-/

public section

noncomputable section
open scoped Pointwise BigOperators

/-- The coordinate-sum linear map on `Fin m`-indexed tuples. -/
private def sumLinearMap {n m : Nat} :
    (Fin m → EuclideanSpace Real (Fin n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
  { toFun := fun x => ∑ i, x i
    map_add' := by
      intro x y
      simp [Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simpa using
        (Finset.smul_sum (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => x i) (r := r)).symm }

/-- The image of the product set under the sum map is the Minkowski sum. -/
private lemma image_sumLinearMap_pi_eq_sum {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) :
    sumLinearMap (n := n) (m := m) '' (Set.pi Set.univ C) = ∑ i, C i := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxmem :
        ∀ i, x i ∈ C i := by
      intro i
      exact (Set.mem_pi.mp hx) i (by simp)
    refine
      (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
          (f := fun i => C i) _).2 ?_
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      exact hxmem i
    · simp [sumLinearMap]
  · intro hy
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
            (f := fun i => C i) y).1 hy with ⟨x, hxmem, hsum⟩
    have hxpi : x ∈ Set.pi Set.univ C := by
      refine (Set.mem_pi).2 ?_
      intro i hi
      exact hxmem (i := i) (by simp)
    refine ⟨x, hxpi, ?_⟩
    simpa [sumLinearMap] using hsum

/-- The block product set in `ℝ^{m n}` associated to `C`. -/
private def blockSet {n m : Nat} (C : Fin m → Set (EuclideanSpace Real (Fin n))) :
    Set (EuclideanSpace Real (Fin (m * n))) :=
  (euclideanSpace_equiv_prod_block (n := n) (m := m)) ⁻¹' Set.pi Set.univ C

/-- The block sum linear map on `EuclideanSpace Real (Fin (m * n))`. -/
private def blockSumLinearMap {n m : Nat} :
    EuclideanSpace Real (Fin (m * n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
  (sumLinearMap (n := n) (m := m)).comp
    (euclideanSpace_equiv_prod_block (n := n) (m := m)).toLinearMap

/-- The block equivalence sends `blockSet` to the product set. -/
private lemma image_equiv_block_eq_pi {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) :
    (euclideanSpace_equiv_prod_block (n := n) (m := m)) '' blockSet (n := n) (m := m) C =
      Set.pi Set.univ C := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [blockSet] using hx
  · intro hy
    refine ⟨(euclideanSpace_equiv_prod_block (n := n) (m := m)).symm y, ?_, by simp⟩
    simpa [blockSet] using hy

/-- Membership in the closure of `blockSet` is coordinatewise closure. -/
private lemma mem_closure_block_iff {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (x : EuclideanSpace Real (Fin (m * n))) :
    x ∈ closure (blockSet (n := n) (m := m) C) ↔
      ∀ i, (euclideanSpace_equiv_prod_block (n := n) (m := m) x) i ∈ closure (C i) := by
  classical
  have hpre :
      closure (blockSet (n := n) (m := m) C) =
        (euclideanSpace_equiv_prod_block (n := n) (m := m)).toContinuousLinearEquiv ⁻¹'
          closure (Set.pi Set.univ C) := by
    simpa [blockSet] using
      (ContinuousLinearEquiv.preimage_closure
        (e := (euclideanSpace_equiv_prod_block (n := n) (m := m)).toContinuousLinearEquiv)
        (s := Set.pi Set.univ C)).symm
  have hx :
      x ∈ closure (blockSet (n := n) (m := m) C) ↔
        (euclideanSpace_equiv_prod_block (n := n) (m := m) x) ∈ closure (Set.pi Set.univ C) := by
    simp [hpre]
  have hx' :
      (euclideanSpace_equiv_prod_block (n := n) (m := m) x) ∈ closure (Set.pi Set.univ C) ↔
        ∀ i, (euclideanSpace_equiv_prod_block (n := n) (m := m) x) i ∈ closure (C i) := by
    simpa using
      (mem_closure_pi (I := Set.univ) (s := C)
        (x := (euclideanSpace_equiv_prod_block (n := n) (m := m) x)))
  exact hx.trans hx'

/-- Recession cone of the block set is coordinatewise recession. -/
private lemma mem_recessionCone_block_iff {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) (hCne : ∀ i, Set.Nonempty (C i))
    (z : EuclideanSpace Real (Fin (m * n))) :
    z ∈ Set.rayRecessionCone ℝ (closure (blockSet (n := n) (m := m) C)) ↔
      ∀ i,
        (euclideanSpace_equiv_prod_block (n := n) (m := m) z) i ∈
          Set.rayRecessionCone ℝ (closure (C i)) := by
  let e := euclideanSpace_equiv_prod_block (n := n) (m := m)
  have hproduct :
      z ∈ Set.rayRecessionCone ℝ (closure (blockSet C)) ↔
        e z ∈ Set.rayRecessionCone ℝ (Set.pi Set.univ (fun i => closure (C i))) := by
    constructor
    · intro hz y hy t ht
      have hx : e.symm y ∈ closure (blockSet C) := by
        apply (mem_closure_block_iff C (e.symm y)).2
        intro i
        simpa [e] using Set.mem_pi.mp hy i (Set.mem_univ i)
      have hmem : ∀ i, e (e.symm y + t • z) i ∈ closure (C i) :=
        (mem_closure_block_iff C (e.symm y + t • z)).1 (hz hx t ht)
      have hmap : e (e.symm y + t • z) = y + t • e z := by simp
      apply Set.mem_pi.mpr
      intro i _
      simpa only [hmap] using hmem i
    · intro hz x hx t ht
      have hmem : e x ∈ Set.pi Set.univ (fun i => closure (C i)) :=
        Set.mem_pi.mpr fun i _ => (mem_closure_block_iff C x).1 hx i
      apply (mem_closure_block_iff C (x + t • z)).2
      intro i
      simpa only [map_add, map_smul] using Set.mem_pi.mp (hz hmem t ht) i (Set.mem_univ i)
  rw [hproduct, Set.rayRecessionCone_pi_univ _ (fun i => (hCne i).mono subset_closure)]
  exact ⟨fun h i => Set.mem_pi.mp h i (Set.mem_univ i), fun h => Set.mem_pi.mpr fun i _ => h i⟩

/-- The block equivalence sends the block recession cone to the product of recession cones. -/
private lemma image_equiv_recessionCone_block_eq_pi {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) (hCne : ∀ i, Set.Nonempty (C i)) :
    (euclideanSpace_equiv_prod_block (n := n) (m := m)) ''
        Set.rayRecessionCone ℝ (closure (blockSet (n := n) (m := m) C)) =
      Set.pi Set.univ (fun i => Set.rayRecessionCone ℝ (closure (C i))) := by
  classical
  let e := euclideanSpace_equiv_prod_block (n := n) (m := m)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine (Set.mem_pi).2 ?_
    intro i hi
    exact (mem_recessionCone_block_iff (C := C) hCne (z := x)).1 hx i
  · intro hy
    have hy' :
        ∀ i, y i ∈ Set.rayRecessionCone ℝ (closure (C i)) := by
      intro i
      exact (Set.mem_pi.mp hy) i (by simp)
    have hx :
        e.symm y ∈ Set.rayRecessionCone ℝ (closure (blockSet (n := n) (m := m) C)) := by
      apply (mem_recessionCone_block_iff (C := C) hCne (z := e.symm y)).2
      intro i
      simpa [e] using hy' i
    refine ⟨e.symm y, hx, by simp [e]⟩

/-- Let `C1, ..., Cm` be non-empty convex sets in `R^n`. Assume that whenever
`z1, ..., zm` satisfy `zi ∈ 0^+ (cl Ci)` and `z1 + ... + zm = 0`, then each `zi` lies in the
lineality space of `cl Ci`. Then `cl (C1 + ... + Cm) = cl C1 + ... + cl Cm` and
`0^+ (cl (C1 + ... + Cm)) = 0^+ (cl C1) + ... + 0^+ (cl Cm)`. In particular, if each `Ci` is
closed then `C1 + ... + Cm` is closed. -/
theorem closure_sum_eq_sum_closure_of_recessionCone_sum_zero_lineality
    {n m : Nat} (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCconv : ∀ i, Convex Real (C i))
    (hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (closure (C i))) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (closure (C i))) :
    closure (∑ i, C i) = ∑ i, closure (C i) ∧
      Set.rayRecessionCone ℝ (closure (∑ i, C i)) =
        ∑ i, Set.rayRecessionCone ℝ (closure (C i)) ∧
      ((∀ i, IsClosed (C i)) → IsClosed (∑ i, C i)) := by
  classical
  let e := euclideanSpace_equiv_prod_block (n := n) (m := m)
  let Cflat : Set (EuclideanSpace Real (Fin (m * n))) := blockSet (n := n) (m := m) C
  let Aflat : EuclideanSpace Real (Fin (m * n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
    blockSumLinearMap (n := n) (m := m)
  have hCflat_ne : Set.Nonempty Cflat := by
    classical
    choose x0 hx0 using hCne
    let xfun : Fin m → EuclideanSpace Real (Fin n) := x0
    have hxpi : xfun ∈ Set.pi Set.univ C := by
      refine (Set.mem_pi).2 ?_
      intro i hi
      exact hx0 i
    let x : EuclideanSpace Real (Fin (m * n)) := e.symm xfun
    have hx : x ∈ Cflat := by
      simpa [Cflat, blockSet, e, x] using hxpi
    exact ⟨x, hx⟩
  have hCflat_conv : Convex Real Cflat := by
    have hpi : Convex Real (Set.pi Set.univ C) := by
      refine convex_pi ?_
      intro i hi
      simpa using hCconv i
    simpa [Cflat, blockSet] using
      (Convex.affine_preimage (f := (e.toLinearMap).toAffineMap) hpi)
  have hlineal_flat :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure Cflat) → Aflat z = 0 →
        z ∈ Set.linealitySpace (closure Cflat) := by
    intro z _hz0 hzrec hzA
    have hzrec' :
        ∀ i, (e z) i ∈ Set.rayRecessionCone ℝ (closure (C i)) :=
      (mem_recessionCone_block_iff (C := C) hCne (z := z)).1 (by
        simpa [Cflat, blockSet] using hzrec)
    have hsum : ∑ i, (e z) i = 0 := by
      simpa [Aflat, blockSumLinearMap, sumLinearMap, e] using hzA
    have hlineal_coord :
        ∀ i, (e z) i ∈ Set.linealitySpace (closure (C i)) :=
      hlineal (fun i => (e z) i) hzrec' hsum
    have hzneg : -z ∈ Set.rayRecessionCone ℝ (closure Cflat) := by
      have hzneg' :
          ∀ i, (e (-z)) i ∈ Set.rayRecessionCone ℝ (closure (C i)) := by
        intro i
        have hlin_i :
            (e z) i ∈ -(Set.rayRecessionCone ℝ (closure (C i))) ∩
              Set.rayRecessionCone ℝ (closure (C i)) := by
          simpa [Set.linealitySpace] using hlineal_coord i
        have hneg_i : - (e z) i ∈ Set.rayRecessionCone ℝ (closure (C i)) := by
          simpa using hlin_i.1
        have : (e (-z)) i = - (e z) i := by simp
        simpa [this] using hneg_i
      have : -z ∈ Set.rayRecessionCone ℝ (closure (blockSet (n := n) (m := m) C)) := by
        exact (mem_recessionCone_block_iff (C := C) hCne (z := -z)).2 hzneg'
      simpa [Cflat, blockSet] using this
    have hzneg' : z ∈ -(Set.rayRecessionCone ℝ (closure Cflat)) := by
      simpa using hzneg
    have : z ∈ -(Set.rayRecessionCone ℝ (closure Cflat)) ∩ Set.rayRecessionCone ℝ (closure Cflat) :=
      ⟨hzneg', hzrec⟩
    simpa [Set.linealitySpace] using this
  have hmain :=
    LinearMap.closure_recessionCone_image_of_kernel_lineality
      (n := m * n) (m := n) (C := Cflat) hCflat_ne hCflat_conv Aflat hlineal_flat
  have he : e '' Cflat = Set.pi Set.univ C := by
    simpa [Cflat, blockSet, e] using (image_equiv_block_eq_pi (C := C))
  have he_closure :
      e '' closure Cflat = Set.pi Set.univ (fun i => closure (C i)) := by
    calc
      e '' closure Cflat = closure (e '' Cflat) := by
        simpa using (e.toContinuousLinearEquiv.image_closure (s := Cflat))
      _ = closure (Set.pi Set.univ C) := by simp [he]
      _ = Set.pi Set.univ (fun i => closure (C i)) := by
        simpa using (closure_pi_set (I := Set.univ) (s := C))
  have he_rec :
      e '' Set.rayRecessionCone ℝ (closure Cflat) =
        Set.pi Set.univ (fun i => Set.rayRecessionCone ℝ (closure (C i))) := by
    simpa [Cflat, blockSet, e] using
      (image_equiv_recessionCone_block_eq_pi (C := C) hCne)
  have hAflat_image :
      Aflat '' Cflat = ∑ i, C i := by
    have hAflat :
        Aflat '' Cflat =
          sumLinearMap (n := n) (m := m) '' (e '' Cflat) := by
      have h := (Set.image_image (sumLinearMap (n := n) (m := m)) (e : _ → _) Cflat)
      simpa [Aflat, blockSumLinearMap] using h.symm
    calc
      Aflat '' Cflat =
          sumLinearMap (n := n) (m := m) '' (e '' Cflat) := hAflat
      _ = sumLinearMap (n := n) (m := m) '' Set.pi Set.univ C := by simp [he]
      _ = ∑ i, C i := image_sumLinearMap_pi_eq_sum (C := C)
  have hAflat_closure :
      Aflat '' closure Cflat = ∑ i, closure (C i) := by
    have hAflat :
        Aflat '' closure Cflat =
          sumLinearMap (n := n) (m := m) '' (e '' closure Cflat) := by
      have h := (Set.image_image (sumLinearMap (n := n) (m := m)) (e : _ → _) (closure Cflat))
      simpa [Aflat, blockSumLinearMap] using h.symm
    calc
      Aflat '' closure Cflat =
          sumLinearMap (n := n) (m := m) '' (e '' closure Cflat) := hAflat
      _ = sumLinearMap (n := n) (m := m) '' Set.pi Set.univ (fun i => closure (C i)) := by
        simp [he_closure]
      _ = ∑ i, closure (C i) := image_sumLinearMap_pi_eq_sum (C := fun i => closure (C i))
  have hAflat_rec :
      Aflat '' Set.rayRecessionCone ℝ (closure Cflat) =
        ∑ i, Set.rayRecessionCone ℝ (closure (C i)) := by
    have hAflat :
        Aflat '' Set.rayRecessionCone ℝ (closure Cflat) =
          sumLinearMap (n := n) (m := m) '' (e '' Set.rayRecessionCone ℝ (closure Cflat)) := by
      have h :=
        (Set.image_image (sumLinearMap (n := n) (m := m)) (e : _ → _)
          (Set.rayRecessionCone ℝ (closure Cflat)))
      simpa [Aflat, blockSumLinearMap] using h.symm
    calc
      Aflat '' Set.rayRecessionCone ℝ (closure Cflat) =
          sumLinearMap (n := n) (m := m) '' (e '' Set.rayRecessionCone ℝ (closure Cflat)) := hAflat
      _ =
          sumLinearMap (n := n) (m := m) ''
            Set.pi Set.univ (fun i => Set.rayRecessionCone ℝ (closure (C i))) := by
        simp [he_rec]
      _ = ∑ i, Set.rayRecessionCone ℝ (closure (C i)) := by
        simpa using
          (image_sumLinearMap_pi_eq_sum
            (C := fun i => Set.rayRecessionCone ℝ (closure (C i))))
  have hclosure :
      closure (∑ i, C i) = ∑ i, closure (C i) := by
    calc
      closure (∑ i, C i) = closure (Aflat '' Cflat) := by simp [hAflat_image]
      _ = Aflat '' closure Cflat := hmain.1
      _ = ∑ i, closure (C i) := hAflat_closure
  have hrec :
      Set.rayRecessionCone ℝ (closure (∑ i, C i)) =
        ∑ i, Set.rayRecessionCone ℝ (closure (C i)) := by
    have hclosure_sum : closure (∑ i, C i) = Aflat '' closure Cflat := by
      calc
        closure (∑ i, C i) = closure (Aflat '' Cflat) := by simp [hAflat_image]
        _ = Aflat '' closure Cflat := hmain.1
    have hrec0 :
        Set.rayRecessionCone ℝ (closure (∑ i, C i)) =
          Set.rayRecessionCone ℝ (Aflat '' closure Cflat) :=
      congrArg (Set.rayRecessionCone ℝ) hclosure_sum
    calc
      Set.rayRecessionCone ℝ (closure (∑ i, C i)) =
          Set.rayRecessionCone ℝ (Aflat '' closure Cflat) := hrec0
      _ = Aflat '' Set.rayRecessionCone ℝ (closure Cflat) := hmain.2.1
      _ = ∑ i, Set.rayRecessionCone ℝ (closure (C i)) := hAflat_rec
  refine ⟨hclosure, hrec, ?_⟩
  intro hCclosed
  have hsum : (∑ i, closure (C i)) = ∑ i, C i := by
    classical
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp
  have hclosure' : closure (∑ i, C i) = ∑ i, C i := by
    calc
      closure (∑ i, C i) = ∑ i, closure (C i) := hclosure
      _ = ∑ i, C i := hsum
  exact (closure_eq_iff_isClosed).1 hclosure'

/-- The sum of finitely many nonempty closed convex sets is closed if every zero-sum
tuple of recession directions belongs coordinatewise to the corresponding lineality spaces. -/
theorem closed_sum_of_closed_sets_of_recessionCone_sum_zero_lineality
    {n m : Nat} (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCconv : ∀ i, Convex Real (C i))
    (hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (closure (C i))) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (closure (C i)))
    (hCclosed : ∀ i, IsClosed (C i)) :
    IsClosed (∑ i, C i) := by
  have h :=
    closure_sum_eq_sum_closure_of_recessionCone_sum_zero_lineality (C := C) hCne hCconv
      hlineal
  exact h.2.2 hCclosed

/-- In the `Fin 2` case, no-opposite-recession implies lineality. -/
private lemma lineality_of_no_opposite_recession_fin2
    {n : Nat} (C : Fin 2 → Set (EuclideanSpace Real (Fin n)))
    (hC0closed : IsClosed (C 0)) (hC1closed : IsClosed (C 1))
    (hopp :
      ∀ z,
        z ∈ Set.rayRecessionCone ℝ (C 0) → -z ∈ Set.rayRecessionCone ℝ (C 1) → z = 0) :
    ∀ z : Fin 2 → EuclideanSpace Real (Fin n),
      (∀ i, z i ∈ Set.rayRecessionCone ℝ (closure (C i))) →
      (∑ i, z i) = 0 →
      ∀ i, z i ∈ Set.linealitySpace (closure (C i)) := by
  classical
  intro z hzrec hsum i
  have hz0 : z 0 ∈ Set.rayRecessionCone ℝ (C 0) := by
    simpa [hC0closed.closure_eq] using hzrec 0
  have hz1 : z 1 ∈ Set.rayRecessionCone ℝ (C 1) := by
    simpa [hC1closed.closure_eq] using hzrec 1
  have hsum' : z 0 + z 1 = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hz1eq : z 1 = -z 0 := by
    have hsum'' : z 1 + z 0 = 0 := by
      simpa [add_comm] using hsum'
    exact eq_neg_of_add_eq_zero_left hsum''
  have hz0neg : -z 0 ∈ Set.rayRecessionCone ℝ (C 1) := by
    simpa [hz1eq] using hz1
  have hz0zero : z 0 = 0 := hopp _ hz0 hz0neg
  have hz1zero : z 1 = 0 := by
    simpa [hz0zero] using hsum'
  fin_cases i
  · simpa [hC0closed.closure_eq, hz0zero, Set.linealitySpace_eq_coe_linealitySubmodule] using
      (zero_mem_linealitySpace (R := ℝ) (P := C 0))
  · simpa [hC1closed.closure_eq, hz1zero, Set.linealitySpace_eq_coe_linealitySubmodule] using
      (zero_mem_linealitySpace (R := ℝ) (P := C 1))

/-- Let `C1` and `C2` be non-empty closed convex sets in `R^n`. Assume there is
no nonzero direction of recession of `C1` whose opposite is a direction of recession of `C2` (in
particular, this holds if either `C1` or `C2` is bounded). Then `C1 + C2` is closed and
`0^+ (C1 + C2) = 0^+ C1 + 0^+ C2`. -/
theorem closed_add_recessionCone_eq_of_no_opposite_recession
    {n : Nat} {C1 C2 : Set (EuclideanSpace Real (Fin n))}
    (hC1ne : Set.Nonempty C1) (hC2ne : Set.Nonempty C2)
    (hC1conv : Convex Real C1) (hC2conv : Convex Real C2)
    (hC1closed : IsClosed C1) (hC2closed : IsClosed C2)
    (hopp :
      ∀ z,
        z ∈ Set.rayRecessionCone ℝ C1 → -z ∈ Set.rayRecessionCone ℝ C2 → z = 0) :
    IsClosed (C1 + C2) ∧
      Set.rayRecessionCone ℝ (C1 + C2) = Set.rayRecessionCone ℝ C1 + Set.rayRecessionCone ℝ C2 := by
  classical
  let C : Fin 2 → Set (EuclideanSpace Real (Fin n)) := fun i => if i = 0 then C1 else C2
  have hCne : ∀ i, Set.Nonempty (C i) := by
    intro i
    fin_cases i
    · simpa [C] using hC1ne
    · simpa [C] using hC2ne
  have hCconv : ∀ i, Convex Real (C i) := by
    intro i
    fin_cases i
    · simpa [C] using hC1conv
    · simpa [C] using hC2conv
  have hCclosed : ∀ i, IsClosed (C i) := by
    intro i
    fin_cases i
    · simpa [C] using hC1closed
    · simpa [C] using hC2closed
  have hC0closed : IsClosed (C 0) := by
    simpa [C] using hC1closed
  have hC1closed' : IsClosed (C 1) := by
    simpa [C] using hC2closed
  have hopp' :
      ∀ z,
        z ∈ Set.rayRecessionCone ℝ (C 0) → -z ∈ Set.rayRecessionCone ℝ (C 1) → z = 0 := by
    intro z hz0 hz1
    have hz0' : z ∈ Set.rayRecessionCone ℝ C1 := by
      simpa [C] using hz0
    have hz1' : -z ∈ Set.rayRecessionCone ℝ C2 := by
      simpa [C] using hz1
    exact hopp z hz0' hz1'
  have hlineal :
      ∀ z : Fin 2 → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (closure (C i))) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (closure (C i)) :=
    lineality_of_no_opposite_recession_fin2 (C := C) hC0closed hC1closed' hopp'
  have h :=
    closure_sum_eq_sum_closure_of_recessionCone_sum_zero_lineality (C := C) hCne hCconv
      hlineal
  have hclosed_sum : IsClosed (∑ i, C i) := h.2.2 hCclosed
  have hclosed : IsClosed (C1 + C2) := by
    simpa [C, Fin.sum_univ_two] using hclosed_sum
  have hCclosed' : ∀ i, closure (C i) = C i := by
    intro i
    exact (hCclosed i).closure_eq
  have hrec' :
      Set.rayRecessionCone ℝ (∑ i, C i) = ∑ i, Set.rayRecessionCone ℝ (C i) := by
    have hrec'' := h.2.1
    rw [hclosed_sum.closure_eq] at hrec''
    simpa [hCclosed'] using hrec''
  have hrec :
      Set.rayRecessionCone ℝ (C1 + C2) = Set.rayRecessionCone ℝ C1 + Set.rayRecessionCone ℝ C2 := by
    simpa [C, Fin.sum_univ_two] using hrec'
  exact ⟨hclosed, hrec⟩

/-- Convexity is preserved when transporting a convex cone through `EuclideanSpace.equiv`. -/
private lemma convex_of_IsConvexCone_image_equiv {n : Nat}
    {K : Set (EuclideanSpace Real (Fin n))}
    (hKcone :
      IsConvexCone n
        (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) K)) :
    Convex Real K := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  have hconv_image : Convex Real (Set.image e K) := hKcone.2
  have hpre :
      Convex Real (e ⁻¹' (Set.image e K)) :=
    (Convex.affine_preimage (f := (e.toLinearMap).toAffineMap) hconv_image)
  have hpre_eq : e ⁻¹' (Set.image e K) = K := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, hxy⟩
      have : x = y := e.injective hxy.symm
      simpa [this] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  simpa [hpre_eq] using hpre

/-- Closure commutes with a finite sum of nonempty convex cones if every zero-sum tuple
from their closures belongs coordinatewise to the corresponding lineality spaces. -/
theorem closure_sum_eq_sum_closure_of_convexCone_sum_zero_lineality
    {n m : Nat} (K : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hKne : ∀ i, Set.Nonempty (K i))
    (hKcone :
      ∀ i,
        IsConvexCone n
          (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) (K i)))
    (hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ closure (K i)) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (closure (K i))) :
    closure (∑ i, K i) = ∑ i, closure (K i) := by
  classical
  have hKconv : ∀ i, Convex Real (K i) := by
    intro i
    exact convex_of_IsConvexCone_image_equiv (K := K i) (hKcone i)
  have hrec : ∀ i, Set.rayRecessionCone ℝ (closure (K i)) = closure (K i) := by
    intro i
    exact
      recessionCone_closure_eq_of_convexCone (K := K i) (hKne i) (hKcone i)
  have hlineal' :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (closure (K i))) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (closure (K i)) := by
    intro z hz hsum
    have hz' : ∀ i, z i ∈ closure (K i) := by
      intro i
      simpa [hrec i] using hz i
    exact hlineal z hz' hsum
  exact
    (closure_sum_eq_sum_closure_of_recessionCone_sum_zero_lineality (C := K) hKne hKconv
        hlineal').1

/-- The Minkowski difference of two nonempty closed convex sets in real coordinate space is
closed if the sets have no common nonzero recession direction. -/
lemma isClosed_sub_of_noCommonRecessionDirections (n : Nat) (C₁ C₂ : Set (Fin n → Real))
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty) (hC₁closed : IsClosed C₁) (hC₂closed : IsClosed C₂)
    (hC₁conv : Convex Real C₁) (hC₂conv : Convex Real C₂)
    (hrec : ∀ y, y ≠ (0 : Fin n → Real) → y ∈ Set.rayRecessionCone ℝ C₁ → y ∈ Set.rayRecessionCone ℝ C₂ →
      False) :
    IsClosed (C₁ - C₂) := by
  classical
  /- Transport the closedness statement to `EuclideanSpace` (the `ℓ^2` norm) via the canonical
     continuous linear equivalence `PiLp 2 ≃L Π`. -/
  let e :
      EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) := by
    simpa [EuclideanSpace] using
      (PiLp.continuousLinearEquiv (p := (2 : ENNReal)) (𝕜 := Real) (β := fun _ : Fin n => Real))
  let A : Set (EuclideanSpace Real (Fin n)) := e ⁻¹' C₁
  let B : Set (EuclideanSpace Real (Fin n)) := e ⁻¹' C₂

  have hAne : A.Nonempty := by
    rcases hC₁ne with ⟨x, hx⟩
    refine ⟨e.symm x, ?_⟩
    simpa [A] using hx
  have hBne : B.Nonempty := by
    rcases hC₂ne with ⟨x, hx⟩
    refine ⟨e.symm x, ?_⟩
    simpa [B] using hx
  have hAclosed : IsClosed A := by
    simpa [A] using hC₁closed.preimage e.continuous
  have hBclosed : IsClosed B := by
    simpa [B] using hC₂closed.preimage e.continuous
  have hAconv : Convex Real A := by
    simpa [A] using hC₁conv.linear_preimage e.toLinearEquiv.toLinearMap
  have hBconv : Convex Real B := by
    simpa [B] using hC₂conv.linear_preimage e.toLinearEquiv.toLinearMap
  have hBne' : (-B).Nonempty := by
    rcases hBne with ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    simpa using hx
  have hBclosed' : IsClosed (-B) := by
    simpa using hBclosed.preimage (continuous_neg : Continuous fun x : EuclideanSpace Real (Fin n) => -x)
  have hBconv' : Convex Real (-B) := hBconv.neg

  have hrec' : ∀ y, y ∈ Set.rayRecessionCone ℝ C₁ → y ∈ Set.rayRecessionCone ℝ C₂ → y = (0 : Fin n → Real) := by
    intro y hy₁ hy₂
    by_cases hy0 : y = 0
    · simp [hy0]
    · exfalso
      exact hrec y hy0 hy₁ hy₂

  have hopp :
      ∀ z,
        z ∈ Set.rayRecessionCone ℝ A → -z ∈ Set.rayRecessionCone ℝ (-B) → z = 0 := by
    intro z hzA hzneg
    have hzB : z ∈ Set.rayRecessionCone ℝ B := by
      have : -(-z) ∈ Set.rayRecessionCone ℝ B :=
        (recessionCone_neg_set_iff (C := B) (y := -z)).1 hzneg
      simpa using this
    -- Transport to the original sets and use `hrec'`.
    have hzC₁' : e.toLinearEquiv z ∈ Set.rayRecessionCone ℝ C₁ :=
      (mem_recessionCone_preimage_linearEquiv_iff e.toLinearEquiv C₁ z).1 hzA
    have hzC₂' : e.toLinearEquiv z ∈ Set.rayRecessionCone ℝ C₂ :=
      (mem_recessionCone_preimage_linearEquiv_iff e.toLinearEquiv C₂ z).1 hzB
    have hzC₁ : e z ∈ Set.rayRecessionCone ℝ C₁ := by simpa using hzC₁'
    have hzC₂ : e z ∈ Set.rayRecessionCone ℝ C₂ := by simpa using hzC₂'
    have : e z = 0 := hrec' (e z) hzC₁ hzC₂
    exact e.injective (this.trans e.map_zero.symm)

  have hclosed_add :
      IsClosed (A + (-B)) :=
    (closed_add_recessionCone_eq_of_no_opposite_recession (C1 := A) (C2 := -B) (hC1ne := hAne)
          (hC2ne := hBne') (hC1conv := hAconv) (hC2conv := hBconv') (hC1closed := hAclosed)
          (hC2closed := hBclosed') (hopp := hopp)).1
  have hClosedAB : IsClosed (A - B) := by
    simpa only [sub_eq_add_neg A B] using hclosed_add
  -- Transport back to the product model `Fin n → ℝ`.
  have hClosedImage : IsClosed (e '' (A - B)) :=
    (Homeomorph.isClosed_image (h := e.toHomeomorph) (s := A - B)).2 hClosedAB
  have himage : e '' (A - B) = C₁ - C₂ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (Set.mem_sub.1 hz) with ⟨a, ha, b, hb, rfl⟩
      refine Set.mem_sub.2 ?_
      refine ⟨e a, ha, e b, hb, by simp⟩
    · intro hx
      rcases (Set.mem_sub.1 hx) with ⟨a, ha, b, hb, rfl⟩
      refine ⟨(e.symm a) - (e.symm b), ?_, by simp⟩
      refine Set.mem_sub.2 ?_
      refine ⟨e.symm a, ?_, e.symm b, ?_, rfl⟩
      · simpa [A] using ha
      · simpa [B] using hb
  simpa [himage] using hClosedImage
