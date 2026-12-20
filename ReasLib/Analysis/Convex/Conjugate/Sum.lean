/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.AdjointImage
public import ReasLib.Analysis.Convex.FunctionClosure.PolyhedralSum
public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.Convex.Polyhedral.Function
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.Polyhedral.Epigraph
import ReasLib.Analysis.Convex.Polyhedral.Function.Conjugate
import ReasLib.Analysis.Convex.Polyhedral.Function.InfimalConvolution
import ReasLib.Analysis.Convex.BlockSum
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Data.EReal.Supremum
import ReasLib.Data.Fin.Split
import Mathlib.Tactic.FinCases

/-!
# Fenchel conjugacy for sums and infimal convolutions

The conjugate of the infimal convolution of a finite family of proper convex
functions is the sum of their conjugates. In the other direction, the conjugate
of the sum of the closures is the closure of the infimal convolution of the
conjugates.

The module gives domain conditions for applying the formula to the original
sum, removing the closure, and attaining the infimum at a dual decomposition.
It treats common relative-interior points and several qualifications involving
polyhedral summands.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 16.
-/

public section

open scoped BigOperators Matrix

namespace ERealConvex

open EuclideanSpace

private lemma neg_sum_of_ne_bot {ι : Type*} (s : Finset ι) (b : ι → EReal)
    (hb : ∀ i ∈ s, b i ≠ ⊥) :
    -(Finset.sum s b) = Finset.sum s (fun i => -b i) := by
  classical
  revert b hb
  refine Finset.induction_on s ?base ?step
  · intro b hb
    simp
  · intro a s ha hs b hb
    have hb_a : b a ≠ ⊥ := hb a (by simp [ha])
    have hb_s : ∀ i ∈ s, b i ≠ ⊥ := by
      intro i hi
      exact hb i (by simp [hi])
    have hs_eq : -(Finset.sum s b) = Finset.sum s (fun i => -b i) := hs b hb_s
    have hs_ne_bot : Finset.sum s b ≠ ⊥ := EReal.finset_sum_ne_bot s b hb_s
    have hneg : -(b a + Finset.sum s b) = -b a - Finset.sum s b :=
      EReal.neg_add (Or.inl hb_a) (Or.inr hs_ne_bot)
    calc
      -(Finset.sum (insert a s) b) = -b a - Finset.sum s b := by
        simpa [Finset.sum_insert, ha] using hneg
      _ = -b a + -(Finset.sum s b) := by simp [sub_eq_add_neg]
      _ = -b a + Finset.sum s (fun i => -b i) := by rw [hs_eq]
      _ = Finset.sum (insert a s) (fun i => -b i) := by
        simp [Finset.sum_insert, ha]

private lemma iSup_fin_sum {n m : Nat}
    (g : Fin m → (Fin n → ℝ) → EReal) :
    iSup (fun x' : Fin m → Fin n → ℝ => ∑ i, g i (x' i)) =
      ∑ i, iSup (fun x : Fin n → ℝ => g i x) := by
  classical
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hsplit :
          iSup (fun x' : Fin (m + 1) → Fin n → ℝ => ∑ i, g i (x' i)) =
            iSup (fun x' : Fin (m + 1) → Fin n → ℝ =>
              g 0 (x' 0) + ∑ i : Fin m, g (Fin.succ i) (x' (Fin.succ i))) := by
        refine iSup_congr ?_
        intro x'
        simp [Fin.sum_univ_succ]
      have hpair :
          iSup (fun x' : Fin (m + 1) → Fin n → ℝ =>
              g 0 (x' 0) + ∑ i : Fin m, g (Fin.succ i) (x' (Fin.succ i))) =
            iSup (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
              g 0 p.1 + ∑ i : Fin m, g (Fin.succ i) (p.2 i)) := by
        refine (Equiv.iSup_congr (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n → ℝ)).symm ?_)
        intro x'
        rfl
      calc
        iSup (fun x' : Fin (m + 1) → Fin n → ℝ => ∑ i, g i (x' i))
            = iSup (fun x' : Fin (m + 1) → Fin n → ℝ =>
                g 0 (x' 0) + ∑ i : Fin m, g (Fin.succ i) (x' (Fin.succ i))) := hsplit
        _ = iSup (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
              g 0 p.1 + ∑ i : Fin m, g (Fin.succ i) (p.2 i)) := hpair
        _ = iSup (fun x : Fin n → ℝ => g 0 x) +
              iSup (fun x' : Fin m → Fin n → ℝ => ∑ i : Fin m, g (Fin.succ i) (x' i)) := by
              exact (EReal.iSup_add_eq_iSup_prod (g 0)
                (fun x' : Fin m → Fin n → ℝ => ∑ i, g i.succ (x' i))).symm
        _ = ∑ i : Fin (m + 1), iSup (fun x : Fin n → ℝ => g i x) := by
              simp [Fin.sum_univ_succ, ih]

private lemma conjugate_blockSum_apply {n m : ℕ}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) (u : Fin m → Fin n → ℝ) :
    fenchelConjugate (fun z => ∑ i, f i (blockProjCoord i z)) (unblock u) =
      ∑ i, fenchelConjugate (f i) (u i) := by
  simp only [fenchelConjugate_eq_iSup]
  rw [← iSup_fin_sum]
  refine Equiv.iSup_congr (blockEquivFun (n := n) (m := m)).toEquiv fun z => ?_
  rw [dotProduct_unblock, ereal_coe_sum, sub_eq_add_neg,
    neg_sum_of_ne_bot _ _ (fun i _ => (hf i).2.2 _ (Set.mem_univ _))]
  rw [← Finset.sum_add_distrib]
  rfl

private lemma adjoint_blockDiag_ofLp {n m : ℕ} (z : EuclideanSpace ℝ (Fin (m * n))) :
    ((blockDiag (n := n) (m := m)).adjoint z).ofLp =
      ∑ i : Fin m, blockProjCoord i z.ofLp := by
  rw [adjoint_blockDiag, LinearMap.sum_apply, WithLp.ofLp_sum]
  exact Finset.sum_congr rfl fun i _ => ofLp_blockProj i z

/-- The Fenchel conjugate of the infimal convolution of a finite family of proper
convex functions is the pointwise sum of their conjugates. -/
theorem conjugate_infConv_family_eq_sum {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    fenchelConjugate (infimalConvolutionFamily f) = fun u => ∑ i, fenchelConjugate (f i) u := by
  let A := blockDiag (n := n) (m := m)
  let g : (Fin (m * n) → ℝ) → EReal := fun z => ∑ i, f i (blockProjCoord i z)
  have hfiber : infimalConvolutionFamily f =
      fun x => fiberInfimum A.adjoint (fun z => g z.ofLp) (WithLp.toLp 2 x) := by
    funext x
    rw [infimalConvolutionFamily_apply, fiberInfimum_apply]
    congr 1
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨WithLp.toLp 2 (unblock u), ?_, ?_⟩
      · apply WithLp.ofLp_injective 2
        simpa [A, adjoint_blockDiag_ofLp, blockProjCoord_unblock] using hu
      · simp [g, blockProjCoord_unblock]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun i => blockProjCoord i z.ofLp,
        (adjoint_blockDiag_ofLp z).symm.trans (congrArg WithLp.ofLp hz), rfl⟩
  rw [hfiber, fenchelConjugate_fiberInfimum]
  funext u
  rw [show A.adjoint.adjoint = A by simp]
  rw [show (A (WithLp.toLp 2 u)).ofLp = unblock (fun _ : Fin m => u) by rfl]
  exact conjugate_blockSum_apply f hf _

/-- The conjugate of the sum of the closures of finitely many proper convex
functions is the closure of the infimal convolution of their conjugates. -/
theorem conjugate_sum_closures_eq_closure_infConv {n m : ℕ}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    fenchelConjugate (fun x => ∑ i, convexFunctionClosure (f i) x) =
      convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
  let g := fun i => fenchelConjugate (f i)
  have hg : ∀ i, ProperConvexFunctionOn Set.univ (g i) :=
    fun i => proper_fenchelConjugate_of_proper n (hf i)
  have hconv : ConvexFunction (infimalConvolutionFamily g) := by
    simpa only [ConvexFunction, infimalConvolutionFamily] using
      convexFunctionOn_inf_sum_of_proper (f := g) hg
  have hsum : fenchelConjugate (infimalConvolutionFamily g) =
      fun x => ∑ i, convexFunctionClosure (f i) x := by
    rw [conjugate_infConv_family_eq_sum g hg]
    funext x
    exact Finset.sum_congr rfl fun i _ =>
      congrFun (biconjugate_eq_convexFunctionClosure (f := f i) (hf i).1) x
  rw [← hsum]
  exact biconjugate_eq_convexFunctionClosure hconv

/-- The conjugate of a finite sum of proper convex functions is the closure of the
infimal convolution of their conjugates if the polyhedral domains and the
relative interiors of the remaining domains have a common point. -/
theorem conjugate_sum_eq_closure_infConv_of_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal) (Ipoly : Set (Fin m))
    (hpoly : ∀ i : Fin m, i ∈ Ipoly ↔ IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i ∈ Ipoly},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // i ∉ Ipoly},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
  have hsum :
      (fun x => ∑ i, convexFunctionClosure (f i) x) =
        convexFunctionClosure (fun x => ∑ i, f i x) :=
    sum_closure_eq_closure_sum_of_polyhedral_epigraphs
      (f := f) (Ipoly := Ipoly) (hpoly := fun i hi ↦ ((hpoly i).mp hi).2) (hproper := hproper) (hdom_ri := hdom_ri)
  calc
    fenchelConjugate (fun x => ∑ i, f i x) =
        fenchelConjugate (convexFunctionClosure (fun x => ∑ i, f i x)) := by
          symm
          simpa using
            (fenchelConjugate_eq_of_convexFunctionClosure n (fun x => ∑ i, f i x))
    _ = fenchelConjugate (fun x => ∑ i, convexFunctionClosure (f i) x) := by
          simp [hsum]
    _ = convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
          simpa using
            (conjugate_sum_closures_eq_closure_infConv f hproper)

/-- For a finite sum of proper convex functions with a polyhedral prefix, a point
in all prefix domains and all tail relative interiors yields the closed
infimal-convolution formula for the conjugate of the sum. -/
lemma conjugate_sum_eq_closure_infConv_of_polyhedral_prefix
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i : Fin m, i.1 < k → IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      convexFunctionClosure
        (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
  classical
  let Ipoly : Set (Fin m) := fun i => IsPolyhedralConvexFunction n (f i)
  have hpolyIpoly : ∀ i : Fin m, i ∈ Ipoly ↔ IsPolyhedralConvexFunction n (f i) := by
    intro i
    rfl
  have hdom_riIpoly :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i ∈ Ipoly},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // i ∉ Ipoly},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))) := by
    rcases hdom_ri with ⟨x0E, hx0E⟩
    refine ⟨x0E, ?_⟩
    refine And.intro ?_ ?_
    · refine Set.mem_iInter.2 ?_
      intro i
      by_cases hik : i.1.1 < k
      · have hLeft :
            x0E ∈
              ⋂ j : {j : Fin m // j.1 < k},
                ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j)) :=
          hx0E.1
        simpa using (Set.mem_iInter.mp hLeft) ⟨i.1, hik⟩
      · have hkLe : k ≤ i.1.1 := Nat.le_of_not_gt hik
        have hRight :
            x0E ∈
              ⋂ j : {j : Fin m // k ≤ j.1},
                euclideanRelativeInterior n
                  ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                    effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j)) :=
          hx0E.2
        have hx0Ri :
            x0E ∈
              euclideanRelativeInterior n
                ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1)) := by
          simpa using (Set.mem_iInter.mp hRight) ⟨i.1, hkLe⟩
        exact
          (euclideanRelativeInterior_subset_closure n
            (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1)))).1 hx0Ri
    · refine Set.mem_iInter.2 ?_
      intro i
      have hNotLt : ¬ i.1.1 < k := by
        intro hik
        exact i.2 (hpoly i.1 hik)
      have hkLe : k ≤ i.1.1 := Nat.le_of_not_gt hNotLt
      have hRight :
          x0E ∈
            ⋂ j : {j : Fin m // k ≤ j.1},
              euclideanRelativeInterior n
                ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j)) :=
        hx0E.2
      simpa using (Set.mem_iInter.mp hRight) ⟨i.1, hkLe⟩
  exact
    conjugate_sum_eq_closure_infConv_of_polyhedral
      (f := f) (Ipoly := Ipoly) (hpoly := hpolyIpoly) (hproper := hproper)
      (hdom_ri := hdom_riIpoly)

/-- Gluing two families of dual vectors across a threshold preserves their
combined vector sum and their combined sum of conjugate values. -/
lemma exists_split_family_with_conjugate_sum
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    {xStar xHead xTail : Fin n → ℝ}
    (headFamily : {i : Fin m // i.1 < k} → Fin n → ℝ)
    (tailFamily : {i : Fin m // k ≤ i.1} → Fin n → ℝ)
    (hHeadSum : (∑ i, headFamily i) = xHead)
    (hTailSum : (∑ i, tailFamily i) = xTail)
    (hHeadTail : xHead + xTail = xStar) :
    ∃ xStarFamily : Fin m → Fin n → ℝ,
      (∑ i, xStarFamily i) = xStar ∧
        (∑ i, fenchelConjugate (f i) (xStarFamily i)) =
          (∑ i : {i : Fin m // i.1 < k}, fenchelConjugate (f i.1) (headFamily i)) +
          (∑ i : {i : Fin m // k ≤ i.1}, fenchelConjugate (f i.1) (tailFamily i)) := by
  let xStarFamily : Fin m → Fin n → ℝ := fun i =>
    if hi : i.1 < k then headFamily ⟨i, hi⟩ else tailFamily ⟨i, Nat.le_of_not_gt hi⟩
  refine ⟨xStarFamily, ?_, ?_⟩
  · calc
      (∑ i, xStarFamily i) =
          (∑ i : {i : Fin m // i.1 < k}, headFamily i) +
          (∑ i : {i : Fin m // k ≤ i.1}, tailFamily i) := by
            simpa [xStarFamily] using
              Fin.sum_piecewise_lt_ge
                (m := m) (k := k) (headVal := headFamily) (tailVal := tailFamily)
      _ = xHead + xTail := by
            simp [hHeadSum, hTailSum]
      _ = xStar := hHeadTail
  · have hsumConjSplit :
        (∑ i : Fin m,
            if hi : i.1 < k then
              fenchelConjugate (f i) (headFamily ⟨i, hi⟩)
            else
              fenchelConjugate (f i) (tailFamily ⟨i, Nat.le_of_not_gt hi⟩)) =
          (∑ i : {i : Fin m // i.1 < k}, fenchelConjugate (f i.1) (headFamily i)) +
            (∑ i : {i : Fin m // k ≤ i.1}, fenchelConjugate (f i.1) (tailFamily i)) :=
      Fin.sum_piecewise_lt_ge
        (m := m) (k := k)
        (headVal := fun i : {i : Fin m // i.1 < k} =>
          fenchelConjugate (f i.1) (headFamily i))
        (tailVal := fun i : {i : Fin m // k ≤ i.1} =>
          fenchelConjugate (f i.1) (tailFamily i))
    calc
      (∑ i, fenchelConjugate (f i) (xStarFamily i)) =
          (∑ i : Fin m,
            if hi : i.1 < k then
              fenchelConjugate (f i) (headFamily ⟨i, hi⟩)
            else
              fenchelConjugate (f i) (tailFamily ⟨i, Nat.le_of_not_gt hi⟩)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hik : i.1 < k
            · simp [xStarFamily, hik]
            · simp [xStarFamily, hik]
      _ =
          (∑ i : {i : Fin m // i.1 < k}, fenchelConjugate (f i.1) (headFamily i)) +
            (∑ i : {i : Fin m // k ≤ i.1}, fenchelConjugate (f i.1) (tailFamily i)) :=
        hsumConjSplit

/-- For two proper convex functions with intersecting relative interiors of their
effective domains, the conjugate of their sum equals the infimal convolution
of their conjugates. Every value below positive infinity is attained by a
split of the form `(xStar - y, y)`. -/
lemma conjugate_add_eq_infConv_of_common_ri
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q)
    (hriInter :
      Set.Nonempty
        (euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) :
    (fenchelConjugate (fun x => p x + q x) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = ⊤ ∨
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y) := by
  let f : Fin 2 → (Fin n → ℝ) → EReal := fun i => Fin.cases p (fun _ => q) i
  let A := blockDiag (n := n) (m := 2)
  let g : (Fin (2 * n) → ℝ) → EReal := fun z => ∑ i, f i (blockProjCoord i z)
  have hf : ∀ i, ProperConvexFunctionOn Set.univ (f i) := by
    intro i
    fin_cases i
    · exact hproperP
    · exact hproperQ
  obtain ⟨x, hxP, hxQ⟩ := hriInter
  let D (i : Fin 2) : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i)
  have hx (i : Fin 2) : x ∈ euclideanRelativeInterior n (D i) := by
    fin_cases i
    · exact hxP
    · exact hxQ
  have hD (i : Fin 2) : Convex ℝ (D i) :=
    (effectiveDomain_convex (hf i).1).linear_preimage
      (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).toLinearMap
  let C (i : Fin 2) := blockProj i ⁻¹' D i
  have hriC (i : Fin 2) : A x ∈ euclideanRelativeInterior (2 * n) (C i) := by
    have hi : A x ∈ blockProj i ⁻¹' euclideanRelativeInterior n (D i) := by
      change blockProj i (A x) ∈ euclideanRelativeInterior n (D i)
      simpa only [A, blockProj_blockDiag] using hx i
    rwa [(euclideanRelativeInterior_preimage_linearMap_eq_and_closure_preimage
      (2 * n) n (blockProj i) (D i) (hD i) ⟨A x, hi⟩).1]
  have hdom : WithLp.ofLp ⁻¹' effectiveDomain Set.univ g = ⋂ i, C i := by
    rw [show effectiveDomain Set.univ g = _ from
      effectiveDomain_blockSum f (fun i y => (hf i).2.2 y (Set.mem_univ y))]
    ext y
    simp only [C, D, Set.mem_preimage, Set.mem_iInter, ofLp_blockProj]
  have hri : ∃ y, A y ∈ euclideanRelativeInterior (2 * n)
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g) := by
    refine ⟨x, ?_⟩
    rw [hdom, euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite (2 * n) C
      (hC := fun i => (hD i).linear_preimage (blockProj i))
      (hri := ⟨A x, Set.mem_iInter.mpr hriC⟩)]
    exact Set.mem_iInter.mpr hriC
  have hval (z : EuclideanSpace ℝ (Fin (2 * n))) :
      fenchelConjugate g z.ofLp =
        fenchelConjugate p (blockProjCoord 0 z.ofLp) +
          fenchelConjugate q (blockProjCoord 1 z.ofLp) := by
    simpa only [g, unblock_blockProjCoord, f, Fin.sum_univ_two,
      ← Fin.succ_zero_eq_one' (n := 1), Fin.cases_zero, Fin.cases_succ] using
      conjugate_blockSum_apply f hf (fun i => blockProjCoord i z.ofLp)
  have hsum (z : EuclideanSpace ℝ (Fin (2 * n))) :
      (A.adjoint z).ofLp = blockProjCoord 0 z.ofLp + blockProjCoord 1 z.ofLp := by
    simpa only [Fin.sum_univ_two] using adjoint_blockDiag_ofLp (n := n) (m := 2) z
  have hpull : (fun y : Fin n → ℝ => g (A (WithLp.toLp 2 y)).ofLp) =
      (fun y => p y + q y) := by
    funext y
    simp only [g, A, ofLp_blockDiag, blockProjCoord_blockDiagCoord, f,
      Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1), Fin.cases_zero, Fin.cases_succ]
  have hfiber (u : Fin n → ℝ) :
      fiberInfimum A.adjoint (fun z => fenchelConjugate g z.ofLp) (WithLp.toLp 2 u) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) u := by
    rw [fiberInfimum_apply]
    refine Eq.trans ?_ (infimal_convolution_eq_sInf_add
      (fenchelConjugate p) (fenchelConjugate q) u).symm
    congr 1
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, _, (hsum z).symm.trans (congrArg WithLp.ofLp hz), hval z⟩
    · rintro ⟨a, b, hab, rfl⟩
      let v : Fin 2 → Fin n → ℝ := fun i => Fin.cases a (fun _ => b) i
      let z : EuclideanSpace ℝ (Fin (2 * n)) := WithLp.toLp 2 (unblock v)
      have hz (i : Fin 2) : blockProjCoord i z.ofLp = v i := blockProjCoord_unblock i v
      refine ⟨z, ?_, ?_⟩
      · apply WithLp.ofLp_injective 2
        simpa only [hsum, hz, v, WithLp.ofLp_toLp, Fin.cases_zero,
          ← Fin.succ_zero_eq_one' (n := 1), Fin.cases_succ] using hab
      · simp only [hval, hz, v, Fin.cases_zero,
          ← Fin.succ_zero_eq_one' (n := 1), Fin.cases_succ]
  obtain ⟨heq, hatt⟩ := conjugate_comp_of_proper_of_mem_ri A g
    (properConvexFunctionOn_blockSum f hf) hri
  refine ⟨?_, ?_⟩
  · simpa only [hpull, hfiber] using heq
  · intro u
    rcases hatt u with ht | ⟨z, hz, hv⟩
    · exact Or.inl ((hfiber u).symm.trans ht)
    · right
      refine ⟨blockProjCoord 1 z.ofLp, ?_⟩
      have hu := (hsum z).symm.trans (congrArg WithLp.ofLp hz)
      rw [(sub_eq_iff_eq_add).mpr hu.symm, ← hval z]
      exact (hv.trans (hfiber u)).symm

/-- If finitely many proper convex functions have a common point in the relative
interiors of their effective domains, the conjugate of their sum is the infimal
convolution of their conjugates. At each dual vector the value is positive
infinity or is attained by an indexed decomposition of that vector. -/
theorem conjugate_sum_eq_infConv_of_common_ri
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hriInter : (⋂ i : Fin m,
      euclideanRelativeInterior n (WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i))).Nonempty) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ∧
    (∀ u : Fin n → ℝ,
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) u = ⊤ ∨
        ∃ v : Fin m → Fin n → ℝ, (∑ i, v i) = u ∧
          (∑ i, fenchelConjugate (f i) (v i)) =
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) u) := by
  let A := blockDiag (n := n) (m := m)
  let g : (Fin (m * n) → ℝ) → EReal := fun z => ∑ i, f i (blockProjCoord i z)
  obtain ⟨x, hx⟩ := hriInter
  let D (i : Fin m) : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i)
  have hD (i : Fin m) : Convex ℝ (D i) :=
    (effectiveDomain_convex (hf i).1).linear_preimage
      (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).toLinearMap
  let C (i : Fin m) := blockProj i ⁻¹' D i
  have hriC (i : Fin m) : A x ∈ euclideanRelativeInterior (m * n) (C i) := by
    have hi : A x ∈ blockProj i ⁻¹' euclideanRelativeInterior n (D i) := by
      change blockProj i (A x) ∈ euclideanRelativeInterior n (D i)
      simpa only [A, blockProj_blockDiag] using Set.mem_iInter.mp hx i
    rwa [(euclideanRelativeInterior_preimage_linearMap_eq_and_closure_preimage
      (m * n) n (blockProj i) (D i) (hD i) ⟨A x, hi⟩).1]
  have hdom : WithLp.ofLp ⁻¹' effectiveDomain Set.univ g = ⋂ i, C i := by
    rw [show effectiveDomain Set.univ g = _ from
      effectiveDomain_blockSum f (fun i y => (hf i).2.2 y (Set.mem_univ y))]
    ext y
    simp only [C, D, Set.mem_preimage, Set.mem_iInter, ofLp_blockProj]
  have hri : ∃ y, A y ∈ euclideanRelativeInterior (m * n)
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g) := by
    refine ⟨x, ?_⟩
    rw [hdom, euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite (m * n) C
      (hC := fun i => (hD i).linear_preimage (blockProj i))
      (hri := ⟨A x, Set.mem_iInter.mpr hriC⟩)]
    exact Set.mem_iInter.mpr hriC
  have hval (z : EuclideanSpace ℝ (Fin (m * n))) :
      fenchelConjugate g z.ofLp = ∑ i, fenchelConjugate (f i) (blockProjCoord i z.ofLp) := by
    simpa only [g, unblock_blockProjCoord] using
      conjugate_blockSum_apply f hf (fun i => blockProjCoord i z.ofLp)
  have hpull : (fun y : Fin n → ℝ => g (A (WithLp.toLp 2 y)).ofLp) =
      (fun y => ∑ i, f i y) := by
    funext y
    simp only [g, A, ofLp_blockDiag, blockProjCoord_blockDiagCoord]
  have hfiber (u : Fin n → ℝ) :
      fiberInfimum A.adjoint (fun z => fenchelConjugate g z.ofLp) (WithLp.toLp 2 u) =
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) u := by
    rw [fiberInfimum_apply, infimalConvolutionFamily_apply]
    congr 1
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun i => blockProjCoord i z.ofLp,
        (adjoint_blockDiag_ofLp z).symm.trans (congrArg WithLp.ofLp hz), hval z⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨WithLp.toLp 2 (unblock v), ?_, ?_⟩
      · apply WithLp.ofLp_injective 2
        simpa only [A, adjoint_blockDiag_ofLp, WithLp.ofLp_toLp, blockProjCoord_unblock] using hv
      · simp only [hval, blockProjCoord_unblock]
  obtain ⟨heq, hatt⟩ := conjugate_comp_of_proper_of_mem_ri A g
    (properConvexFunctionOn_blockSum f hf) hri
  refine ⟨?_, ?_⟩
  · simpa only [hpull, hfiber] using heq
  · intro u
    rcases hatt u with ht | ⟨z, hz, hv⟩
    · exact Or.inl ((hfiber u).symm.trans ht)
    · exact Or.inr ⟨fun i => blockProjCoord i z.ofLp,
        (adjoint_blockDiag_ofLp z).symm.trans (congrArg WithLp.ofLp hz),
        (hval z).symm.trans (hv.trans (hfiber u))⟩

/-- If proper convex functions have a common relative-interior point in their effective
domains, the infimal convolution of their Fenchel conjugates equals its convex-function
closure. At each dual vector the value is positive infinity or is attained by a
decomposition of that vector. -/
theorem infConv_conjugates_closed_attained_of_common_ri
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hri : (⋂ i : Fin m,
      euclideanRelativeInterior n (WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i))).Nonempty) :
    (convexFunctionClosure (infimalConvolutionFamily fun i => fenchelConjugate (f i)) =
        infimalConvolutionFamily fun i => fenchelConjugate (f i)) ∧
      ∀ u : Fin n → ℝ,
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) u = ⊤ ∨
          ∃ v : Fin m → Fin n → ℝ, (∑ i, v i) = u ∧
            (∑ i, fenchelConjugate (f i) (v i)) =
              infimalConvolutionFamily (fun i => fenchelConjugate (f i)) u := by
  obtain ⟨heq, hattain⟩ := conjugate_sum_eq_infConv_of_common_ri f hf hri
  refine ⟨?_, hattain⟩
  rw [← heq]
  obtain ⟨x, hx⟩ := hri
  have hfinite : (∑ i, f i (WithLp.ofLp x)) ≠ ⊤ := by
    refine EReal.finset_sum_ne_top _ _ fun i _ => ?_
    exact mem_effectiveDomain_imp_ne_top
      ((euclideanRelativeInterior_subset_closure n
        (WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i))).1 (Set.mem_iInter.mp hx i))
  have hclosed := fenchelConjugate_closedConvex n (fun x => ∑ i, f i x)
  exact convexFunctionClosure_eq_of_closedConvexFunction ⟨hclosed.2, hclosed.1⟩
    (fenchelConjugate_ne_bot_of_exists_ne_top n _ ⟨WithLp.ofLp x, hfinite⟩)

/-- For a nonempty tail of a finite family of proper convex functions whose
tail domains have a common relative-interior point, every conjugate value of
the filtered tail sum is attained by a decomposition over the tail indices. -/
theorem conjugate_tail_sum_attained
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hklt : k < m)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hriTail :
      Set.Nonempty
        (⋂ i : {i : Fin m // k ≤ i.1},
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1))))
    (xTail : Fin n → ℝ) :
    ∃ tailFamily : {i : Fin m // k ≤ i.1} → Fin n → ℝ,
      (∑ i, tailFamily i) = xTail ∧
        fenchelConjugate
            (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) xTail =
          ∑ i : {i : Fin m // k ≤ i.1},
            fenchelConjugate (f i.1) (tailFamily i) := by
  classical
  let J : Type := {i : Fin m // k ≤ i.1}
  let fJ : J → (Fin n → ℝ) → EReal := fun j => f j.1
  let kTail : ℕ := Fintype.card J
  let eJ : J ≃ Fin kTail := Fintype.equivFin J
  let fFin : Fin kTail → (Fin n → ℝ) → EReal := fun i => fJ (eJ.symm i)
  have hproperFin :
      ∀ i : Fin kTail,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fFin i) := by
    intro i
    simpa [fFin, fJ] using hproper (eJ.symm i).1
  have hriFin :
      Set.Nonempty
        (⋂ i : Fin kTail,
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fFin i))) := by
    rcases hriTail with ⟨x0E, hx0E⟩
    refine ⟨x0E, Set.mem_iInter.2 ?_⟩
    intro i
    simpa [fFin, fJ] using (Set.mem_iInter.mp hx0E) (eJ.symm i)
  have hconj := conjugate_sum_eq_infConv_of_common_ri fFin hproperFin hriFin
  have hsumFinToJ :
      (fun x => ∑ i : Fin kTail, fFin i x) = (fun x => ∑ j : J, fJ j x) := by
    funext x
    have hsumEq :=
      Fintype.sum_equiv eJ
        (fun j : J => fJ j x)
        (fun i : Fin kTail => fJ (eJ.symm i) x)
        (by intro j; simp)
    simpa [fFin] using hsumEq.symm
  have hsumJToFilter :
      (fun x => ∑ j : J, fJ j x) =
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) := by
    funext x
    simpa [J, fJ] using
      (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m => k ≤ i.1)
        (f := fun i : Fin m => f i x))
  have hsumFinToFilter :
      (fun x => ∑ i : Fin kTail, fFin i x) =
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) :=
    hsumFinToJ.trans hsumJToFilter
  have hJnonempty : Nonempty J := by
    refine ⟨⟨⟨k, hklt⟩, le_rfl⟩⟩
  have hFinNonempty : Nonempty (Fin kTail) := hJnonempty.map eJ
  have htailFinWitness :
      ∃ tailFinFamily : Fin kTail → Fin n → ℝ,
        (∑ i, tailFinFamily i) = xTail ∧
          (∑ i, fenchelConjugate (fFin i) (tailFinFamily i)) =
            infimalConvolutionFamily (fun i : Fin kTail => fenchelConjugate (fFin i)) xTail := by
    rcases hconj.2 xTail with htop | hatt
    · obtain ⟨v, hv, hvalue⟩ := infimalConvolutionFamily_attains_of_eq_top hFinNonempty xTail htop
      exact ⟨v, hv, hvalue.symm⟩
    · exact hatt
  rcases htailFinWitness with ⟨tailFinFamily, hsumTailFin, hvalTailFin⟩
  let tailFamily : J → Fin n → ℝ := fun j => tailFinFamily (eJ j)
  have hsumTailJ : (∑ j : J, tailFamily j) = xTail := by
    calc
      (∑ j : J, tailFamily j) =
          ∑ i : Fin kTail, tailFamily (eJ.symm i) := by
            simpa [tailFamily] using
              (Fintype.sum_equiv eJ
                (fun j : J => tailFamily j)
                (fun i : Fin kTail => tailFamily (eJ.symm i))
                (by intro j; simp [tailFamily]))
      _ = ∑ i : Fin kTail, tailFinFamily i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [tailFamily]
      _ = xTail := hsumTailFin
  have hsumConjJEqFin :
      (∑ j : J, fenchelConjugate (f j.1) (tailFamily j)) =
        ∑ i : Fin kTail, fenchelConjugate (fFin i) (tailFinFamily i) := by
    calc
      (∑ j : J, fenchelConjugate (f j.1) (tailFamily j)) =
          ∑ i : Fin kTail, fenchelConjugate (f (eJ.symm i).1) (tailFamily (eJ.symm i)) := by
            simpa using
              (Fintype.sum_equiv eJ
                (fun j : J => fenchelConjugate (f j.1) (tailFamily j))
                (fun i : Fin kTail =>
                  fenchelConjugate (f (eJ.symm i).1) (tailFamily (eJ.symm i)))
                (by intro j; simp))
      _ = ∑ i : Fin kTail, fenchelConjugate (fFin i) (tailFinFamily i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [fFin, fJ, tailFamily]
  refine ⟨tailFamily, hsumTailJ, ?_⟩
  have hconjTailFin :
      fenchelConjugate (fun x => ∑ i : Fin kTail, fFin i x) xTail =
        ∑ i : Fin kTail, fenchelConjugate (fFin i) (tailFinFamily i) := by
    calc
      fenchelConjugate (fun x => ∑ i : Fin kTail, fFin i x) xTail =
          infimalConvolutionFamily (fun i : Fin kTail => fenchelConjugate (fFin i)) xTail := by
            simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g xTail) hconj.1
      _ = ∑ i : Fin kTail, fenchelConjugate (fFin i) (tailFinFamily i) := hvalTailFin.symm
  calc
    fenchelConjugate
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) xTail =
      fenchelConjugate (fun x => ∑ i : Fin kTail, fFin i x) xTail := by rw [hsumFinToFilter]
    _ = ∑ i : Fin kTail, fenchelConjugate (fFin i) (tailFinFamily i) := hconjTailFin
    _ = ∑ i : J, fenchelConjugate (f i.1) (tailFamily i) := hsumConjJEqFin.symm

/-- A minimizing binary split lifts to a full-family decomposition when each
block conjugate value is attained by a decomposition over its own indices. -/
theorem exists_full_split_of_block_attainment
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (p q : (Fin n → ℝ) → EReal)
    (hheadBlockAttained :
      ∀ xHead : Fin n → ℝ,
        ∃ headFamily : {i : Fin m // i.1 < k} → Fin n → ℝ,
          (∑ i, headFamily i) = xHead ∧
            fenchelConjugate p xHead =
              ∑ i : {i : Fin m // i.1 < k},
                fenchelConjugate (f i.1) (headFamily i))
    (htailBlockAttained :
      ∀ xTail : Fin n → ℝ,
        ∃ tailFamily : {i : Fin m // k ≤ i.1} → Fin n → ℝ,
          (∑ i, tailFamily i) = xTail ∧
            fenchelConjugate q xTail =
              ∑ i : {i : Fin m // k ≤ i.1},
                fenchelConjugate (f i.1) (tailFamily i))
    {xStar y : Fin n → ℝ}
    (hbinaryValue :
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
        fenchelConjugate p (xStar - y) + fenchelConjugate q y) :
    ∃ xStarFamily : Fin m → Fin n → ℝ,
      (∑ i, xStarFamily i) = xStar ∧
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
          ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  rcases hheadBlockAttained (xStar - y) with ⟨headFamily, hHeadSum, hHeadVal⟩
  rcases htailBlockAttained y with ⟨tailFamily, hTailSum, hTailVal⟩
  have hHeadTail : (xStar - y) + y = xStar := by
    exact sub_add_cancel xStar y
  rcases
      exists_split_family_with_conjugate_sum
        (f := f) (headFamily := headFamily) (tailFamily := tailFamily)
        (hHeadSum := hHeadSum) (hTailSum := hTailSum) (hHeadTail := hHeadTail) with
    ⟨xStarFamily, hsumFamily, hsumValue⟩
  refine ⟨xStarFamily, hsumFamily, ?_⟩
  calc
    infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
        fenchelConjugate p (xStar - y) + fenchelConjugate q y := hbinaryValue
    _ =
        (∑ i : {i : Fin m // i.1 < k}, fenchelConjugate (f i.1) (headFamily i)) +
        (∑ i : {i : Fin m // k ≤ i.1}, fenchelConjugate (f i.1) (tailFamily i)) := by
          rw [hHeadVal, hTailVal]
    _ = ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
          simpa using hsumValue.symm

/-- For two proper convex functions, if the left function is polyhedral and its
domain meets the relative interior of the right domain, the conjugate of the
sum is the closure of the infimal convolution of the conjugates. -/
theorem conjugate_add_eq_closure_infConv_of_polyhedral_left
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hpolyP : IsPolyhedralConvexFunction n p)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q)
    (hnonemptyDomInterRi :
      Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) :
    fenchelConjugate (fun x => p x + q x) =
      convexFunctionClosure
        (infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) := by
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i => Fin.cases p (fun _ => q) i
  have hpolyTwo :
      ∀ i : Fin 2, i.1 < 1 → IsPolyhedralConvexFunction n (fTwo i) := by
    intro i hi
    fin_cases i
    · exact hpolyP
    · exact False.elim (Nat.not_lt.mpr (Nat.le_refl 1) hi)
  have hproperTwo :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · exact hproperP
    · exact hproperQ
  have hdomRiTwo :
      Set.Nonempty
        ((⋂ i : {i : Fin 2 // i.1 < 1},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTwo i)))
          ∩
          (⋂ i : {i : Fin 2 // 1 ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTwo i)))) := by
    rcases hnonemptyDomInterRi with ⟨x0, hx0⟩
    refine ⟨x0, ?_⟩
    refine And.intro ?_ ?_
    · refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · exact hx0.1
      · exact False.elim (Nat.not_lt.mpr (Nat.le_refl 1) hi)
    · refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · exact False.elim (Nat.not_le.mpr (Nat.zero_lt_one) hi)
      · exact hx0.2
  have hclosureTwo :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) =
        convexFunctionClosure
          (infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i))) :=
    conjugate_sum_eq_closure_infConv_of_polyhedral_prefix
      (f := fTwo) (k := 1) hpolyTwo hproperTwo hdomRiTwo
  have hcase :
      (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
        (fun i : Fin 2 => if i = 0 then fenchelConjugate p else fenchelConjugate q) := by
    funext i
    fin_cases i <;> rfl
  have htwo :
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q) =
        infimalConvolutionFamily (fun i : Fin 2 =>
          if i = 0 then fenchelConjugate p else fenchelConjugate q) :=
    infimal_convolution_eq_family_two (fenchelConjugate p) (fenchelConjugate q)
  rw [htwo, ← hcase]
  simpa only [fTwo, Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1),
    Fin.cases_zero, Fin.cases_succ] using hclosureTwo

/-- For two proper convex functions with polyhedral left function and a point
in its domain and in the relative interior of the right domain, the conjugate
of the sum is bounded above by the infimal convolution of the conjugates. -/
theorem conjugate_add_le_infConv_of_polyhedral_left
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hpolyP : IsPolyhedralConvexFunction n p)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q)
    (hnonemptyDomInterRi :
      Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) :
    fenchelConjugate (fun x => p x + q x) ≤
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := by
  rw [conjugate_add_eq_closure_infConv_of_polyhedral_left p q
    hpolyP hproperP hproperQ hnonemptyDomInterRi]
  exact convexFunctionClosure_le_self (f := _)

/-- The infimal convolution of the Fenchel conjugates of two proper convex
functions is convex. -/
theorem convex_infConv_conjugates
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q) :
    ConvexFunction (infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) := by
  have htwo :
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q) =
        infimalConvolutionFamily (fun i : Fin 2 =>
          if i = 0 then fenchelConjugate p else fenchelConjugate q) :=
    infimal_convolution_eq_family_two (fenchelConjugate p) (fenchelConjugate q)
  rw [htwo]
  exact convexFunctionOn_inf_sum_of_proper (m := 2) (by
    intro i
    fin_cases i
    · simpa using proper_fenchelConjugate_of_proper n hproperP
    · simpa using proper_fenchelConjugate_of_proper n hproperQ)

/-- For two proper convex functions with polyhedral left function whose domain
meets the relative interior of the right domain, the conjugate of the sum is
bounded above by the infimal convolution of the conjugates. Every positive
infinity value of that convolution is attained by a split. -/
theorem conjugate_add_le_infConv_and_top_split
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hpolyP : IsPolyhedralConvexFunction n p)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q)
    (hnonemptyDomInterRi :
      Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) :
    (fenchelConjugate (fun x => p x + q x) ≤
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q))
      ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = (⊤ : EReal) →
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y) := by
  refine ⟨conjugate_add_le_infConv_of_polyhedral_left p q
    hpolyP hproperP hproperQ hnonemptyDomInterRi, ?_⟩
  intro xStar htop
  exact infimal_convolution.exists_minimizer_of_eq_top htop


/-- If the conjugate of the sum of `p` and `q` is bounded above by the infimal convolution of
their conjugates, exact equality with a split at each point or value `⊤` is equivalent to
the reverse inequality and split attainment wherever the convolution is different from `⊤`. -/
theorem conjugate_add_eq_top_or_split_iff_reverse_le_ne_top_split
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hforward : fenchelConjugate (fun x => p x + q x) ≤
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) :
    ((fenchelConjugate (fun x => p x + q x) =
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = ⊤ ∨
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y)) ↔
    ((infimal_convolution (fenchelConjugate p) (fenchelConjugate q) ≤
      fenchelConjugate (fun x => p x + q x)) ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≠ ⊤ →
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y)) := by
  constructor
  · rintro ⟨heq, hsplit⟩
    exact ⟨heq.ge, fun xStar hne => (hsplit xStar).resolve_left hne⟩
  · rintro ⟨hreverse, hsplit⟩
    refine ⟨le_antisymm hforward hreverse, fun xStar => ?_⟩
    by_cases htop : infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = ⊤
    · exact Or.inl htop
    · exact Or.inr (hsplit xStar htop)

/-- When the prefix is empty, the mixed domain qualification gives a common
relative-interior point for the effective domains of the proper convex summands.
The conjugate of the sum equals the infimal convolution of the conjugates,
and every dual vector admits an attaining decomposition, including at `⊤`. -/
theorem conjugate_sum_eq_infConv_attained_of_prefix_zero
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hk0 : k = 0)
    (hmPos : 0 < m)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ∧
      ∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  obtain ⟨x, hx⟩ := hdom_ri
  have hri :
      (⋂ i : Fin m, euclideanRelativeInterior n
        ((fun y : EuclideanSpace ℝ (Fin n) => (y : Fin n → ℝ)) ⁻¹'
          effectiveDomain Set.univ (f i))).Nonempty := by
    refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
    exact Set.mem_iInter.mp hx.2 ⟨i, hk0.symm ▸ Nat.zero_le i.1⟩
  obtain ⟨heq, hattain⟩ := conjugate_sum_eq_infConv_of_common_ri f hproper hri
  refine ⟨heq, fun xStar => ?_⟩
  rcases hattain xStar with htop | ⟨u, hsum, hval⟩
  · exact infimalConvolutionFamily_attains_of_eq_top ⟨⟨0, hmPos⟩⟩ xStar htop
  · exact ⟨u, hsum, hval.symm⟩

/-- A common effective-domain point for proper convex functions gives a finite
lower bound for the infimal convolution of their conjugates at every dual vector. -/
private theorem conjugate_infConv_ne_bot_of_common_domain
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    {x : Fin n → ℝ} (hx : ∀ i, x ∈ effectiveDomain Set.univ (f i))
    (y : Fin n → ℝ) :
    infimalConvolutionFamily (fun i => fenchelConjugate (f i)) y ≠ ⊥ := by
  let a (i : Fin m) := (f i x).toReal
  have ha (i : Fin m) : (a i : EReal) = f i x :=
    EReal.coe_toReal (mem_effectiveDomain_imp_ne_top (hx i))
      ((hproper i).2.2 x (Set.mem_univ x))
  suffices ((x ⬝ᵥ y - ∑ i, a i : ℝ) : EReal) ≤
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) y from
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) this)
  rw [infimalConvolutionFamily_apply]
  refine le_sInf ?_
  rintro _ ⟨u, hu, rfl⟩
  have hdot : x ⬝ᵥ y = ∑ i, x ⬝ᵥ u i := by
    rw [← hu, dotProduct_sum]
  rw [hdot, ← Finset.sum_sub_distrib, ereal_coe_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [EReal.coe_sub, ha]
  exact le_sSup ⟨x, rfl⟩

/-- Each proper polyhedral convex summand equals its convex-function closure. -/
private lemma closure_eq_self_each_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    ∀ i : Fin m, convexFunctionClosure (f i) = f i := by
  intro i
  have hclosed : ERealFunction.ClosedConvexFunction (f i) :=
    (hpoly i).closed_of_proper (hproper i)
  have hbot : ∀ x : Fin n → ℝ, f i x ≠ (⊥ : EReal) := by
    intro x
    exact (hproper i).2.2 x (by simp)
  exact convexFunctionClosure_eq_of_closedConvexFunction (f := f i) hclosed hbot

/-- The conjugate of a finite sum of proper polyhedral convex functions equals the closure
of the infimal convolution of their conjugates. -/
private lemma conjugate_sum_eq_closure_infConv_of_all_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
  simpa only [closure_eq_self_each_polyhedral f hpoly hproper] using
    conjugate_sum_closures_eq_closure_infConv f hproper

/-- The infimal convolution of the conjugates of finitely many proper convex functions
has a value below `⊤` at the sum of finite points of the conjugates. -/
private lemma exists_infConv_conjugates_ne_top
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    ∃ xStar : Fin n → ℝ,
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar ≠ (⊤ : EReal) := by
  classical
  choose u r hu using fun i =>
    properConvexFunctionOn_exists_finite_point (proper_fenchelConjugate_of_proper n (hproper i))
  refine ⟨∑ i, u i, ?_⟩
  have hle : infimalConvolutionFamily (fun i => fenchelConjugate (f i)) (∑ i, u i) ≤
      ∑ i, fenchelConjugate (f i) (u i) := by
    rw [infimalConvolutionFamily_apply]
    exact sInf_le ⟨u, rfl, rfl⟩
  exact ne_top_of_le_ne_top
    (EReal.finset_sum_ne_top _ _ fun i _ => by rw [hu i]; exact EReal.coe_ne_top _) hle

/-- The infimal convolution of the conjugates of finitely many proper convex functions
is proper if their effective domains share a point. -/
lemma proper_infConv_conjugates_of_common_domain
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) := by
  let g := fun i => fenchelConjugate (f i)
  have hg (i : Fin m) : ProperConvexFunctionOn Set.univ (g i) :=
    proper_fenchelConjugate_of_proper n (hproper i)
  obtain ⟨x, hx⟩ := hdom
  have hbot (y : Fin n → ℝ) : infimalConvolutionFamily g y ≠ ⊥ :=
    conjugate_infConv_ne_bot_of_common_domain f hproper (Set.mem_iInter.mp hx) y
  obtain ⟨y, hy⟩ := exists_infConv_conjugates_ne_top f hproper
  refine (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ _).2
    ⟨convexFunctionOn_inf_sum_of_proper hg, ⟨y, ?_⟩, fun z hz =>
      ⟨hbot z, mem_effectiveDomain_imp_ne_top hz⟩⟩
  rw [effectiveDomain_eq]
  exact ⟨Set.mem_univ y, lt_top_iff_ne_top.mpr hy⟩

/-- A common effective-domain point for a finite family also belongs to every tail domain. -/
private lemma common_domain_tail
    {n k : ℕ} (f : Fin (k + 1) → (Fin n → ℝ) → EReal)
    (hdom :
      Set.Nonempty
        (⋂ i : Fin (k + 1), effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))) :
    Set.Nonempty
      (⋂ j : Fin k, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f (Fin.succ j))) := by
  rcases hdom with ⟨x0, hx0⟩
  refine ⟨x0, ?_⟩
  refine Set.mem_iInter.2 ?_
  intro j
  exact (Set.mem_iInter.mp hx0) (Fin.succ j)

/-- For proper convex summands with a common effective-domain point, the full
infimal convolution of the conjugates is bounded by the binary head-tail convolution. -/
private lemma infConv_conjugates_succ_le
    {n k : ℕ} (f : Fin (k + 1) → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin (k + 1), effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
    (xStar : Fin n → ℝ) :
    infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar ≤
      infimal_convolution
        (fenchelConjugate (f 0))
        (fun y =>
          infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y)
        xStar := by
  classical
  unfold infimal_convolution
  refine le_iInf fun x0 => ?_
  let y := xStar - x0
  have hxy : x0 + y = xStar := add_sub_cancel _ _
  let fTail : Fin k → (Fin n → ℝ) → EReal := fun j => f j.succ
  have hproperTail :
      ∀ j, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTail j) := by
    intro j
    simpa [fTail] using hproper (Fin.succ j)
  have hdomTail :
      Set.Nonempty
        (⋂ j : Fin k, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTail j)) := by
    simpa [fTail] using
      common_domain_tail
        (f := f) (hdom := hdom)
  have htailNeBot :
      ∀ y' : Fin n → ℝ,
        infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (fTail j)) y' ≠ (⊥ : EReal) := by
    intro y'
    obtain ⟨x, hx⟩ := hdomTail
    exact conjugate_infConv_ne_bot_of_common_domain fTail hproperTail (Set.mem_iInter.mp hx) y'
  let A : Set EReal :=
    {w : EReal |
      ∃ xStarFamily : Fin (k + 1) → Fin n → ℝ,
        (∑ i, xStarFamily i) = xStar ∧
          w = ∑ i, fenchelConjugate (f i) (xStarFamily i)}
  let T : Set EReal :=
    {w : EReal |
      ∃ tailFamily : Fin k → Fin n → ℝ,
        (∑ j, tailFamily j) = y ∧
          w = ∑ j, fenchelConjugate (f (Fin.succ j)) (tailFamily j)}
  change sInf A ≤
    fenchelConjugate (f 0) x0 +
      infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y
  have hA_le_head_add_tail :
      ∀ t : EReal, t ∈ T → sInf A ≤ fenchelConjugate (f 0) x0 + t := by
    intro t ht
    rcases ht with ⟨tailFamily, hTailSum, rfl⟩
    let xStarFamily : Fin (k + 1) → Fin n → ℝ :=
      Fin.cases (motive := fun _ : Fin (k + 1) => Fin n → ℝ) x0 tailFamily
    have hsumFull : (∑ i, xStarFamily i) = xStar := by
      calc
        (∑ i, xStarFamily i) = x0 + ∑ j : Fin k, tailFamily j := by
          simpa [xStarFamily] using
            (Fin.sum_univ_succ (f := xStarFamily))
        _ = x0 + y := by simp [hTailSum]
        _ = xStar := hxy
    have hmemA :
        (∑ i, fenchelConjugate (f i) (xStarFamily i)) ∈ A := by
      refine ⟨xStarFamily, hsumFull, rfl⟩
    have hsInf_le :
        sInf A ≤ ∑ i, fenchelConjugate (f i) (xStarFamily i) := sInf_le hmemA
    have hsumValue :
        (∑ i, fenchelConjugate (f i) (xStarFamily i)) =
          fenchelConjugate (f 0) x0 +
            ∑ j : Fin k, fenchelConjugate (f (Fin.succ j)) (tailFamily j) := by
      simpa [xStarFamily] using
        (Fin.sum_univ_succ
          (f := fun i : Fin (k + 1) => fenchelConjugate (f i) (xStarFamily i)))
    exact hsumValue ▸ hsInf_le
  have htailDef :
      infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y = sInf T := by
    rfl
  have hheadNeBot : fenchelConjugate (f 0) x0 ≠ (⊥ : EReal) := by
    exact
      (proper_fenchelConjugate_of_proper n (hproper 0)).2.2 x0 (by simp)
  by_cases hheadTop : fenchelConjugate (f 0) x0 = (⊤ : EReal)
  · have htailNeBot' :
      infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y ≠ (⊥ : EReal) := by
      simpa [fTail] using htailNeBot y
    have hrightTop :
        fenchelConjugate (f 0) x0 +
            infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y =
          (⊤ : EReal) := by
      simpa [hheadTop] using
        (EReal.top_add_of_ne_bot (x := infimalConvolutionFamily
          (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y) htailNeBot')
    have hsInfA_le_top : sInf A ≤ (⊤ : EReal) := le_top
    rw [hrightTop]
    exact hsInfA_le_top
  · let r : ℝ := (fenchelConjugate (f 0) x0).toReal
    have hheadCoe :
        fenchelConjugate (f 0) x0 = ((r : ℝ) : EReal) := by
      change fenchelConjugate (f 0) x0 = (((fenchelConjugate (f 0) x0).toReal : ℝ) : EReal)
      exact (EReal.coe_toReal hheadTop hheadNeBot).symm
    have hsub_le_t : ∀ t : EReal, t ∈ T → sInf A - (r : EReal) ≤ t := by
      intro t ht
      have hsInfA_le_head_t :
          sInf A ≤ fenchelConjugate (f 0) x0 + t := hA_le_head_add_tail t ht
      have hsInfA_le_r_t :
          sInf A ≤ (r : EReal) + t := by simpa [hheadCoe]
        using hsInfA_le_head_t
      have hsInfA_le_t_r : sInf A ≤ t + (r : EReal) := by
        simpa [add_comm, add_left_comm, add_assoc] using hsInfA_le_r_t
      exact EReal.sub_le_of_le_add hsInfA_le_t_r
    have hsub_le_sInfT : sInf A - (r : EReal) ≤ sInf T := by
      refine le_sInf ?_
      intro t ht
      exact hsub_le_t t ht
    have hsInfA_le_sInfT_add_r : sInf A ≤ sInf T + (r : EReal) := by
      exact
        (EReal.sub_le_iff_le_add
          (h₁ := Or.inl (EReal.coe_ne_bot r))
          (h₂ := Or.inl (EReal.coe_ne_top r))).1 hsub_le_sInfT
    have hsInfA_le_r_add_sInfT : sInf A ≤ (r : EReal) + sInf T := by
      simpa [add_comm, add_left_comm, add_assoc] using hsInfA_le_sInfT_add_r
    rwa [hheadCoe, htailDef]

/-- For proper convex summands with a common effective-domain point, the infimal
convolution of their conjugates splits into a binary convolution of the head and tail. -/
private lemma infConv_conjugates_succ
    {n k : ℕ} (f : Fin (k + 1) → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin (k + 1), effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))) :
    infimalConvolutionFamily (fun i => fenchelConjugate (f i)) =
      infimal_convolution
        (fenchelConjugate (f 0))
        (fun y =>
          infimalConvolutionFamily (fun j : Fin k => fenchelConjugate (f (Fin.succ j))) y) := by
  funext xStar
  exact le_antisymm (infConv_conjugates_succ_le f hproper hdom xStar)
    (infimal_convolution_le_family_succ (fun i => fenchelConjugate (f i)) xStar)

/-- The infimal convolution of the conjugates of proper polyhedral convex functions
with a common effective-domain point equals its convex-function closure. -/
private lemma closure_infConv_conjugates_eq_self
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))) :
    convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) := by
  let g := infimalConvolutionFamily (fun i => fenchelConjugate (f i))
  have hproperG : ProperConvexFunctionOn Set.univ g :=
    proper_infConv_conjugates_of_common_domain f hproper hdom
  have hpolyG : IsPolyhedralConvexFunction n g :=
    IsPolyhedralConvexFunction.infimalConvolutionFamily_polyhedral
      (fun i => fenchelConjugate (f i))
      (fun i => polyhedralConvexFunction_fenchelConjugate n (f i) (hpoly i))
      (fun i => proper_fenchelConjugate_of_proper n (hproper i))
  exact convexFunctionClosure_eq_of_closedConvexFunction (hpolyG.closed_of_proper hproperG)
    (fun x => hproperG.2.2 x (Set.mem_univ x))

/-- For a finite family of proper polyhedral convex functions with a common
effective-domain point, the Fenchel conjugate of the pointwise sum equals the
infimal convolution of their Fenchel conjugates. -/
theorem conjugate_sum_eq_infConv_of_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) := by
  calc
    fenchelConjugate (fun x => ∑ i, f i x) =
        convexFunctionClosure (infimalConvolutionFamily (fun i => fenchelConjugate (f i))) :=
      conjugate_sum_eq_closure_infConv_of_all_polyhedral
        (f := f) (hpoly := hpoly) (hproper := hproper)
    _ = infimalConvolutionFamily (fun i => fenchelConjugate (f i)) :=
      closure_infConv_conjugates_eq_self
        (f := f) (hpoly := hpoly) (hproper := hproper) (hdom := hdom)

/-- In positive dimension there is a nonzero vector at which the infimal convolution
of an empty conjugate family lacks an attaining split. -/
private lemma exists_ne_zero_nonattaining_empty_conjugates
    {n : ℕ} (hn : 0 < n) (f : Fin 0 → (Fin n → ℝ) → EReal) :
    ∃ xStar : Fin n → ℝ,
      xStar ≠ 0 ∧
        ¬ ∃ xStarFamily : Fin 0 → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let x : Fin n → ℝ := Pi.single i 1
  have hx : x ≠ 0 := by
    intro h
    simpa [x] using congrFun h i
  exact ⟨x, hx, fun h => hx
    ((infimalConvolutionFamily_attains_iff_of_isEmpty (fun i => fenchelConjugate (f i)) x).mp h)⟩

/-- In positive dimension the infimal convolution of an empty conjugate family
fails to attain at some vector. -/
private lemma not_forall_attains_empty_conjugates
    {n : ℕ} (hn : 0 < n) (f : Fin 0 → (Fin n → ℝ) → EReal) :
    ¬ (∀ yStar : Fin n → ℝ,
        ∃ yStarFamily : Fin 0 → Fin n → ℝ,
          (∑ i, yStarFamily i) = yStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) yStar =
              ∑ i, fenchelConjugate (f i) (yStarFamily i)) := by
  intro hall
  rcases
      exists_ne_zero_nonattaining_empty_conjugates
        (n := n) hn (f := f) with
    ⟨yStar, _, hyNoWitness⟩
  exact hyNoWitness (hall yStar)

/-- For a nonempty family of proper polyhedral convex functions with a common
effective-domain point, the infimal convolution of the conjugates either
has value `⊤` or has an attaining split at each dual vector. -/
private lemma infConv_conjugates_top_or_attained
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
    (hmPos : 0 < m)
    (xStar : Fin n → ℝ) :
    infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar = ⊤ ∨
      ∃ xStarFamily : Fin m → Fin n → ℝ,
        (∑ i, xStarFamily i) = xStar ∧
          (∑ i, fenchelConjugate (f i) (xStarFamily i)) =
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar := by
  let g := fun i => fenchelConjugate (f i)
  by_cases htop : infimalConvolutionFamily g xStar = ⊤
  · exact Or.inl htop
  · obtain ⟨x, hx⟩ := hdom
    have hbot := conjugate_infConv_ne_bot_of_common_domain f hproper (Set.mem_iInter.mp hx) xStar
    obtain ⟨u, hsum, hval⟩ :=
      (IsPolyhedralConvexFunction.infimalConvolutionFamily g hmPos
        (fun i => polyhedralConvexFunction_fenchelConjugate n (f i) (hpoly i))
        (fun i => proper_fenchelConjugate_of_proper n (hproper i))).2 xStar
        (EReal.coe_toReal htop hbot).symm
    exact Or.inr ⟨u, hsum, hval.symm⟩

/-- For a nonempty finite family of proper polyhedral convex functions with a
common effective-domain point, the infimal convolution of their Fenchel
conjugates attains at every dual vector, including at value `⊤`. -/
theorem infConv_conjugates_attained_of_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
    (hmPos : 0 < m)
    (xStar : Fin n → ℝ) :
    ∃ xStarFamily : Fin m → Fin n → ℝ,
      (∑ i, xStarFamily i) = xStar ∧
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
          ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  rcases infConv_conjugates_top_or_attained f hpoly hproper hdom hmPos xStar with
    htop | ⟨u, hsum, hval⟩
  · exact infimalConvolutionFamily_attains_of_eq_top ⟨⟨0, hmPos⟩⟩ xStar htop
  · exact ⟨u, hsum, hval.symm⟩

/-- When the prefix includes every summand, proper polyhedral convex functions with a
common effective-domain point have an exact conjugate sum formula. The conjugate of
their sum equals the infimal convolution of their conjugates, and every dual vector
admits an attaining decomposition. -/
theorem conjugate_sum_eq_infConv_attained_of_prefix_full
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hkm : k = m)
    (hmPos : 0 < m)
    (hpoly : ∀ i : Fin m, i.1 < k → IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ∧
      ∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  have hprefix (i : Fin m) : i.1 < k := hkm.symm ▸ i.isLt
  obtain ⟨x, hx⟩ := hdom_ri
  have hdom (i : Fin m) : (x : Fin n → ℝ) ∈ effectiveDomain Set.univ (f i) :=
    Set.mem_iInter.mp hx.1 ⟨i, hprefix i⟩
  have hcommon : (⋂ i : Fin m, effectiveDomain Set.univ (f i)).Nonempty :=
    ⟨(x : Fin n → ℝ), Set.mem_iInter.mpr hdom⟩
  have hpolyAll (i : Fin m) := hpoly i (hprefix i)
  exact ⟨conjugate_sum_eq_infConv_of_polyhedral f hpolyAll hproper hcommon,
    infConv_conjugates_attained_of_polyhedral f hpolyAll hproper hcommon hmPos⟩

end ERealConvex
