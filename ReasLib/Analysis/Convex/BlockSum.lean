/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Data.EReal.Supremum

/-!
# Separable convex sums over coordinate blocks

For a finite sum of extended-real functions evaluated on disjoint coordinate
blocks, the effective domain is the intersection of the block preimages of
the summand domains, provided the summands avoid negative infinity. Proper
convex summands give a proper convex sum, and projecting its effective domain
onto a block recovers that summand's domain. The support function of the sum's
effective domain splits into the sum of the block-domain support functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

open EuclideanSpace
open scoped BigOperators

/-- Effective domain of a block-sum is the intersection of block preimages. -/
lemma effectiveDomain_blockSum
    {n m : Nat} (f : Fin m → (Fin n → ℝ) → EReal)
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal)) :
    let g : (Fin (m * n) → ℝ) → EReal :=
      fun x => ∑ i, f i (blockProjCoord (n := n) (m := m) i x)
    effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g =
      ⋂ i : Fin m,
        (blockProjCoord (n := n) (m := m) i) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
  intro g
  rw [effectiveDomain_univ_eq_effective_domain]
  rw [effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot
    (fun i x => f i (blockProjCoord i x)) (fun i x => hnotbot i (blockProjCoord i x))]
  ext x
  simp only [Set.mem_iInter, Set.mem_preimage, effectiveDomain_univ_eq_effective_domain,
    mem_effective_domain]

/-- Properness of the block-sum function assembled from proper convex summands. -/
lemma properConvexFunctionOn_blockSum {n m : Nat}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin (m * n) → ℝ))
      (fun x => ∑ i, f i (blockProjCoord (n := n) (m := m) i x)) := by
  classical
  have hproper :
      ∀ i : Fin m,
        ProperConvexFunctionOn (Set.univ : Set (Fin (m * n) → ℝ))
          (fun x => f i (blockProjCoord (n := n) (m := m) i x)) := by
    intro i
    exact
      properConvexFunctionOn_precomp_linearMap_surjective
        (A := blockProjCoord (n := n) (m := m) i)
        (hA := blockProjCoord_surjective (n := n) (m := m) i)
        (hf := hf i)
  choose x0 hx0 using fun i => properConvexFunctionOn_effectiveDomain_nonempty (hf i)
  have hnot_top_term : ∀ i : Fin m, f i (x0 i) ≠ (⊤ : EReal) := by
    intro i
    exact mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → ℝ))) (f := f i) (x := x0 i) (hx0 i)
  have hnot_top_sum :
      ∑ i, f i (x0 i) ≠ (⊤ : EReal) := by
    exact EReal.finset_sum_ne_top Finset.univ _ (fun i _ => hnot_top_term i)
  have hexists :
      ∃ x : Fin (m * n) → ℝ,
        (∑ i, f i (blockProjCoord (n := n) (m := m) i x)) ≠ (⊤ : EReal) := by
    refine ⟨unblock (n := n) (m := m) x0, ?_⟩
    simpa [blockProjCoord_unblock] using hnot_top_sum
  simpa using
    (properConvexFunctionOn_sum_of_exists_ne_top
      (f := fun i x => f i (blockProjCoord (n := n) (m := m) i x))
      hproper hexists)

/-- Image of the block projection on the block-sum effective domain. -/
lemma blockProj_image_effectiveDomain_blockSum {n m : Nat}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (i : Fin m) :
    let g : (Fin (m * n) → ℝ) → EReal :=
      fun x => ∑ j, f j (blockProjCoord (n := n) (m := m) j x)
    (blockProj (n := n) (m := m) i) ''
        ((fun z : EuclideanSpace ℝ (Fin (m * n)) => (z : Fin (m * n) → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g) =
      ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) := by
  classical
  intro g
  have hnotbot : ∀ j : Fin m, ∀ x, f j x ≠ (⊥ : EReal) := by
    intro j x
    exact (hf j).2.2 x (by simp)
  have hdom :
      effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g =
        ⋂ j : Fin m,
          (blockProjCoord (n := n) (m := m) j) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j) := by
    simpa [g] using
      (effectiveDomain_blockSum
        (n := n) (m := m) (f := f) hnotbot)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' :
        (z : Fin (m * n) → ℝ) ∈
          ⋂ j : Fin m,
            (blockProjCoord (n := n) (m := m) j) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j) := by
      have hz'' : (z : Fin (m * n) → ℝ) ∈
          effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g := hz
      simpa [hdom] using hz''
    have hz_i :
        blockProjCoord (n := n) (m := m) i (z : Fin (m * n) → ℝ) ∈
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
      have hz_i' := (Set.mem_iInter.mp hz' i)
      simpa [Set.mem_preimage] using hz_i'
    have hz_i' :
        (blockProj (n := n) (m := m) i z : Fin n → ℝ) ∈
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
      simpa [ofLp_blockProj] using hz_i
    simpa using hz_i'
  · intro hy
    have hy' :
        (y : Fin n → ℝ) ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := hy
    choose x0 hx0 using fun j => properConvexFunctionOn_effectiveDomain_nonempty (hf j)
    let xBlocks : Fin m → Fin n → ℝ :=
      fun j => if h : j = i then (y : Fin n → ℝ) else x0 j
    let zFun : Fin (m * n) → ℝ := unblock (n := n) (m := m) xBlocks
    let z : EuclideanSpace ℝ (Fin (m * n)) := WithLp.toLp 2 zFun
    have hz_blocks :
        zFun ∈
          ⋂ j : Fin m,
            (blockProjCoord (n := n) (m := m) j) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j) := by
      refine Set.mem_iInter.2 ?_
      intro j
      have hblock :
          blockProjCoord (n := n) (m := m) j zFun = xBlocks j := by
        simpa [zFun] using
          (blockProjCoord_unblock (n := n) (m := m) j xBlocks)
      have hxj :
          xBlocks j ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j) := by
        by_cases hji : j = i
        · subst hji
          simpa [xBlocks] using hy'
        · simpa [xBlocks, hji] using hx0 j
      simpa [Set.mem_preimage, hblock] using hxj
    have hz_fun :
        zFun ∈ effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g := by
      simpa [hdom] using hz_blocks
    have hz_pre :
        z ∈ ((fun z : EuclideanSpace ℝ (Fin (m * n)) => (z : Fin (m * n) → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g) := by
      simpa [z, zFun] using hz_fun
    have hblockE :
        (blockProj (n := n) (m := m) i z : Fin n → ℝ) = xBlocks i := by
      simpa [ofLp_blockProj, z, zFun] using
        (blockProjCoord_unblock (n := n) (m := m) i xBlocks)
    refine ⟨z, hz_pre, ?_⟩
    ext j
    simp [hblockE, xBlocks]

/-- Support function of a block-sum domain dominates the sum of blockwise support functions. -/
private lemma sum_support_domain_le_support_blockSum {n m : Nat}
    (f : Fin m → (Fin n → ℝ) → EReal) (xStar : Fin m → Fin n → ℝ)
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal)) :
    let g : (Fin (m * n) → ℝ) → EReal :=
      fun x => ∑ i, f i (blockProjCoord (n := n) (m := m) i x)
    ∑ i : Fin m,
        SupportFunction.coordinate (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) ≤
      SupportFunction.coordinate (effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g)
        (unblock (n := n) (m := m) xStar) := by
  classical
  intro g
  let domi : Fin m → Set (Fin n → ℝ) := fun i =>
    effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)
  let S : Fin m → Set EReal := fun i =>
    {z : EReal | ∃ x ∈ domi i, z = ((dotProduct x (xStar i) : ℝ) : EReal)}
  let sumSet : Finset (Fin m) → Set EReal := fun s =>
    {z : EReal | ∃ xBlocks : Fin m → Fin n → ℝ,
      (∀ i ∈ s, xBlocks i ∈ domi i) ∧
      z = Finset.sum s (fun i =>
        ((dotProduct (xBlocks i) (xStar i) : ℝ) : EReal))}
  have hsumSet :
      ∀ s : Finset (Fin m), sSup (sumSet s) = Finset.sum s (fun i => sSup (S i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have hsumSet0 : sumSet (∅ : Finset (Fin m)) = ({0} : Set EReal) := by
        ext z
        constructor
        · rintro ⟨xBlocks, _, rfl⟩
          simp
        · intro hz
          rcases hz with rfl
          refine ⟨fun _ => 0, ?_, by simp⟩
          intro i hi
          simp at hi
      simp [hsumSet0]
    · intro i s hi hs
      have hsumSet_ins :
          sumSet (insert i s) = Set.image2 (· + ·) (sumSet s) (S i) := by
        ext z
        constructor
        · rintro ⟨xBlocks, hx, rfl⟩
          have hx_i : xBlocks i ∈ domi i := hx i (by simp)
          have hx_s : ∀ j ∈ s, xBlocks j ∈ domi j := by
            intro j hj
            have hj' : j ∈ insert i s := by
              simp [hj]
            exact hx j hj'
          have hz1 :
              (Finset.sum s
                  (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal))) ∈ sumSet s :=
            ⟨xBlocks, hx_s, rfl⟩
          have hz2 :
              ((dotProduct (xBlocks i) (xStar i) : ℝ) : EReal) ∈ S i :=
            ⟨xBlocks i, hx_i, rfl⟩
          have hsum :
              Finset.sum (insert i s)
                  (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal)) =
                (Finset.sum s
                    (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal))) +
                  ((dotProduct (xBlocks i) (xStar i) : ℝ) : EReal) := by
            simp [Finset.sum_insert, hi, add_comm]
          exact ⟨_, hz1, _, hz2, hsum.symm⟩
        · rintro ⟨z1, hz1, z2, hz2, rfl⟩
          rcases hz1 with ⟨xBlocks, hxBlocks, rfl⟩
          rcases hz2 with ⟨xi, hxi, rfl⟩
          let xBlocks' : Fin m → Fin n → ℝ := fun j => if h : j = i then xi else xBlocks j
          have hxBlocks' : ∀ j ∈ insert i s, xBlocks' j ∈ domi j := by
            intro j hj
            by_cases hji : j = i
            · subst hji
              simp [xBlocks', hxi]
            · have hj' : j ∈ s := by
                simpa [Finset.mem_insert, hji] using hj
              have hxj := hxBlocks j hj'
              simp [xBlocks', hji, hxj]
          have hsum_s :
              Finset.sum s
                  (fun j => ((dotProduct (xBlocks' j) (xStar j) : ℝ) : EReal)) =
                Finset.sum s
                  (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hji : j ≠ i := by
              exact fun hji => hi (by simpa [hji] using hj)
            simp [xBlocks', hji]
          have hxBlocks'i : xBlocks' i = xi := by
            simp [xBlocks']
          have hsum :
              Finset.sum (insert i s)
                  (fun j => ((dotProduct (xBlocks' j) (xStar j) : ℝ) : EReal)) =
                (Finset.sum s
                    (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal))) +
                  ((dotProduct xi (xStar i) : ℝ) : EReal) := by
            calc
              Finset.sum (insert i s)
                  (fun j => ((dotProduct (xBlocks' j) (xStar j) : ℝ) : EReal)) =
                ((dotProduct (xBlocks' i) (xStar i) : ℝ) : EReal) +
                  Finset.sum s
                    (fun j => ((dotProduct (xBlocks' j) (xStar j) : ℝ) : EReal)) := by
                simp [Finset.sum_insert, hi]
              _ =
                ((dotProduct xi (xStar i) : ℝ) : EReal) +
                  Finset.sum s
                    (fun j => ((dotProduct (xBlocks' j) (xStar j) : ℝ) : EReal)) := by
                simp [hxBlocks'i]
              _ =
                ((dotProduct xi (xStar i) : ℝ) : EReal) +
                  Finset.sum s
                    (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal)) := by
                simp [hsum_s]
              _ =
                (Finset.sum s
                    (fun j => ((dotProduct (xBlocks j) (xStar j) : ℝ) : EReal))) +
                  ((dotProduct xi (xStar i) : ℝ) : EReal) := by
                simp [add_comm]
          exact ⟨xBlocks', hxBlocks', hsum.symm⟩
      have hs' : sSup (sumSet s) = Finset.sum s (fun j => sSup (S j)) := hs
      calc
        sSup (sumSet (insert i s)) =
            sSup (Set.image2 (· + ·) (sumSet s) (S i)) := by
              simp [hsumSet_ins]
        _ = sSup (sumSet s) + sSup (S i) := by
              simpa using (EReal.sSup_image2_add (sumSet s) (S i))
        _ = (Finset.sum s (fun j => sSup (S j))) + sSup (S i) := by
              simp [hs']
        _ = Finset.sum (insert i s) (fun j => sSup (S j)) := by
              simp [Finset.sum_insert, hi, add_comm]
  have hsum :
      ∑ i : Fin m,
          SupportFunction.coordinate (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) =
        sSup (sumSet (Finset.univ : Finset (Fin m))) := by
    have h := hsumSet (Finset.univ : Finset (Fin m))
    refine (Finset.sum_congr rfl ?_).trans h.symm
    intro i _
    rw [SupportFunction.coordinate_apply]
    congr 1
    ext z
    simp only [S, domi, Set.mem_image, Set.mem_ofPred_eq, eq_comm]
  have hsubset :
      sumSet (Finset.univ : Finset (Fin m)) ⊆
        {z : EReal |
          ∃ x ∈ effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g,
            z =
              ((dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) : EReal)} := by
    intro z hz
    rcases hz with ⟨xBlocks, hxBlocks, rfl⟩
    have hxBlocks' : ∀ i : Fin m, xBlocks i ∈ domi i := by
      intro i
      exact hxBlocks i (by simp)
    let x : Fin (m * n) → ℝ := unblock (n := n) (m := m) xBlocks
    have hx_dom :
        x ∈ effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g := by
      have hdom :
          effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g =
            ⋂ i : Fin m,
              (blockProjCoord (n := n) (m := m) i) ⁻¹' domi i := by
        simpa [g, domi] using
          (effectiveDomain_blockSum
            (n := n) (m := m) (f := f) hnotbot)
      have hx_mem :
          x ∈
            ⋂ i : Fin m,
              (blockProjCoord (n := n) (m := m) i) ⁻¹' domi i := by
        refine Set.mem_iInter.2 ?_
        intro i
        have hblock :
            blockProjCoord (n := n) (m := m) i x = xBlocks i := by
          simpa [x] using
            (blockProjCoord_unblock (n := n) (m := m) i xBlocks)
        have hx_i : xBlocks i ∈ domi i := hxBlocks' i
        simpa [Set.mem_preimage, hblock] using hx_i
      simpa [hdom, domi] using hx_mem
    have hdot :
        dotProduct x (unblock (n := n) (m := m) xStar) =
          ∑ i : Fin m, dotProduct (xBlocks i) (xStar i) := by
      simpa [x, blockProjCoord_unblock] using
        (dotProduct_unblock (n := n) (m := m)
          (xStar := xStar) (x := x))
    have hsum_coe :
        (∑ i : Fin m, ((dotProduct (xBlocks i) (xStar i) : ℝ) : EReal)) =
          ((∑ i : Fin m, dotProduct (xBlocks i) (xStar i) : ℝ) : EReal) := by
      exact (EReal.coe_finsetSum Finset.univ
          (fun i => dotProduct (xBlocks i) (xStar i))).symm
    refine ⟨x, hx_dom, ?_⟩
    calc
      (∑ i : Fin m, ((dotProduct (xBlocks i) (xStar i) : ℝ) : EReal))
          = ((∑ i : Fin m, dotProduct (xBlocks i) (xStar i) : ℝ) : EReal) := hsum_coe
      _ = ((dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) : EReal) := by
            simp [hdot]
  have hsSup_le :
      sSup (sumSet (Finset.univ : Finset (Fin m))) ≤
        SupportFunction.coordinate
            (effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g)
            (unblock (n := n) (m := m) xStar) := by
    rw [SupportFunction.coordinate_apply]
    apply sSup_le_sSup
    intro z hz
    obtain ⟨x, hx, heq⟩ := hsubset hz
    exact ⟨x, hx, heq.symm⟩
  simpa [hsum] using hsSup_le

/-- Support function of a block-sum effective domain splits by blocks. -/
lemma support_domain_blockSum {n m : Nat}
    (f : Fin m → (Fin n → ℝ) → EReal) (xStar : Fin m → Fin n → ℝ)
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal)) :
    let g : (Fin (m * n) → ℝ) → EReal :=
      fun x => ∑ i, f i (blockProjCoord (n := n) (m := m) i x)
    SupportFunction.coordinate (effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g)
        (unblock (n := n) (m := m) xStar) =
      ∑ i : Fin m,
        SupportFunction.coordinate (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) := by
  classical
  intro g
  -- The `≤` direction follows from bounding each block contribution by its own support function.
  refine le_antisymm ?_ ?_
  · rw [SupportFunction.coordinate_apply]
    refine sSup_le ?_
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    have hx' :
        (x : Fin (m * n) → ℝ) ∈
          ⋂ i : Fin m,
            (blockProjCoord (n := n) (m := m) i) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
      have hdom :
          effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g =
            ⋂ i : Fin m,
              (blockProjCoord (n := n) (m := m) i) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
        simpa [g] using
          (effectiveDomain_blockSum
            (n := n) (m := m) (f := f) hnotbot)
      simpa [hdom] using (hx : (x : Fin (m * n) → ℝ) ∈
        effectiveDomain (Set.univ : Set (Fin (m * n) → ℝ)) g)
    have hsum_le :
        ((dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) : EReal) ≤
          ∑ i : Fin m,
            SupportFunction.coordinate
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) := by
      have hsum :
          (dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) =
            ∑ i : Fin m,
              dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) := by
        simpa using
          (dotProduct_unblock (n := n) (m := m)
            (xStar := xStar) (x := x))
      have hle :
          ∀ i : Fin m,
            ((dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) : EReal) ≤
              SupportFunction.coordinate
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) := by
        intro i
        have hx_i :
            blockProjCoord (n := n) (m := m) i (x : Fin (m * n) → ℝ) ∈
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
          have hx_i' := (Set.mem_iInter.mp hx' i)
          simpa [Set.mem_preimage] using hx_i'
        rw [SupportFunction.coordinate_apply]
        exact le_sSup ⟨blockProjCoord i x, hx_i, rfl⟩
      have hsumE :
          ((dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) : EReal) =
            ∑ i : Fin m,
              ((dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) : EReal) := by
        have hsum_coe :
            (∑ i : Fin m,
                ((dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) :
                  EReal)) =
              ((∑ i : Fin m,
                  dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) :
                EReal) := by
          exact (EReal.coe_finsetSum Finset.univ
              (fun i =>
                dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i))).symm
        calc
          ((dotProduct x (unblock (n := n) (m := m) xStar) : ℝ) : EReal) =
              ((∑ i : Fin m,
                  dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) :
                EReal) := by
            simp [hsum]
          _ = ∑ i : Fin m,
              ((dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) :
                EReal) := by
            exact hsum_coe.symm
      have hsum_le' :
          (∑ i : Fin m,
              ((dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) : ℝ) : EReal)) ≤
            ∑ i : Fin m,
              SupportFunction.coordinate
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) (xStar i) :=
        Finset.sum_le_sum (fun i _ => hle i)
      simpa [hsumE] using hsum_le'
    exact hsum_le
  · -- The reverse inequality requires splitting the supremum over independent block choices.
    simpa [g] using
      (sum_support_domain_le_support_blockSum
        (n := n) (m := m) (f := f) (xStar := xStar) (hnotbot := hnotbot))

end ERealConvex
