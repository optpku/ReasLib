/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Infimum

/-!
# Infima of separable sums

The infimum of `f a + g b` over independent choices of `a` and `b` equals the
sum of the two infima if each function takes some value below positive infinity.
The equality also covers functions whose infimum or individual values are
negative infinity.

The same identity holds for a finite family of independent objectives on possibly
different types, including an empty family.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 28.
-/

@[expose] public section

open scoped BigOperators

/-- A separable sum of two extended-real functions has infimum equal to the sum
of the infima when each function has a value below positive infinity. Either
function may take the value negative infinity. -/
theorem EReal.iInf_prod_add_of_exists_lt_top {α β : Type*} (f : α → EReal) (g : β → EReal)
    (hf : ∃ a, f a < ⊤) (hg : ∃ b, g b < ⊤) :
    (⨅ p : α × β, f p.1 + g p.2) = (⨅ a, f a) + (⨅ b, g b) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine le_antisymm (EReal.le_add_of_forall_gt ?_ ?_ ?_) ?_
  · exact Or.inr ((iInf_le g b).trans_lt hb).ne
  · exact Or.inl ((iInf_le f a).trans_lt ha).ne
  · intro x hx y hy
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hx
    obtain ⟨v, hv⟩ := iInf_lt_iff.mp hy
    exact (iInf_le _ (u, v)).trans (add_le_add hu.le hv.le)
  · exact le_iInf (fun p => add_le_add (iInf_le f p.1) (iInf_le g p.2))

/-- The sum over a dependent family indexed by `Fin m` separates under infimum
when each block has a value below positive infinity. -/
private lemma iInf_sum_fin_eq_sum_iInf_of_exists_lt_top
    {m : ℕ} {α : Fin m → Type*}
    (g : ∀ i : Fin m, α i → EReal)
    (hfinite : ∀ i : Fin m, ∃ a : α i, g i a < (⊤ : EReal)) :
    (⨅ z : (i : Fin m) → α i, ∑ i : Fin m, g i (z i)) =
      ∑ i : Fin m, (⨅ a : α i, g i a) := by
  classical
  induction m with
  | zero =>
      -- With no blocks there is only the empty family, so both sides are the empty sum.
      simp
  | succ m ih =>
      have hsnoc :
          (⨅ z : (i : Fin (m + 1)) → α i, ∑ i : Fin (m + 1), g i (z i)) =
            (⨅ p : α (Fin.last m) × ((i : Fin m) → α i.castSucc),
              ∑ i : Fin (m + 1), g i ((Fin.snoc p.2 p.1) i)) := by
        -- Reindex the dependent family by its last block together with the cast-succ tail.
        simpa using
          (Equiv.iInf_congr (Fin.snocEquiv α).symm
            (f := fun z : (i : Fin (m + 1)) → α i => ∑ i : Fin (m + 1), g i (z i))
            (g := fun p : α (Fin.last m) × ((i : Fin m) → α i.castSucc) =>
              ∑ i : Fin (m + 1), g i ((Fin.snoc p.2 p.1) i))
            (fun z => by simp [Fin.snocEquiv_symm_apply]))
      rw [hsnoc]
      have hRewrite :
          (⨅ p : α (Fin.last m) × ((i : Fin m) → α i.castSucc),
              ∑ i : Fin (m + 1), g i ((Fin.snoc p.2 p.1) i)) =
            (⨅ p : α (Fin.last m) × ((i : Fin m) → α i.castSucc),
              (∑ i : Fin m, g (Fin.castSucc i) (p.2 i)) + g (Fin.last m) p.1) := by
        -- Splitting the `Fin (m + 1)` sum isolates the last block.
        refine iInf_congr ?_
        intro p
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc]
      rw [hRewrite]
      have hTailWitness :
          ∃ z : (i : Fin m) → α i.castSucc,
            (∑ i : Fin m, g (Fin.castSucc i) (z i)) < (⊤ : EReal) := by
        -- Choose a finite witness independently for each tail block and sum them.
        have hTail : ∀ i : Fin m, ∃ a, g i.castSucc a < ⊤ :=
          fun i => hfinite i.castSucc
        choose z hz using hTail
        exact ⟨z, lt_top_iff_ne_top.mpr
          (EReal.finset_sum_ne_top Finset.univ _ (fun i _ => (hz i).ne))⟩
      have hLastWitness :
          ∃ a : α (Fin.last m), g (Fin.last m) a < (⊤ : EReal) :=
        hfinite (Fin.last m)
      have hCommute :
          (⨅ p : α (Fin.last m) × ((i : Fin m) → α i.castSucc),
              (∑ i : Fin m, g (Fin.castSucc i) (p.2 i)) + g (Fin.last m) p.1) =
            (⨅ p : ((i : Fin m) → α i.castSucc) × α (Fin.last m),
              (∑ i : Fin m, g (Fin.castSucc i) (p.1 i)) + g (Fin.last m) p.2) := by
        -- Swap the last block and the tail family so the two-factor splitting lemma applies.
        refine (Equiv.iInf_congr
          (Equiv.prodComm (α (Fin.last m)) ((i : Fin m) → α i.castSucc)) ?_)
        intro p
        simp [add_comm]
      rw [hCommute]
      rw [EReal.iInf_prod_add_of_exists_lt_top
        (fun z : (i : Fin m) → α i.castSucc => ∑ i : Fin m, g (Fin.castSucc i) (z i))
        (fun a : α (Fin.last m) => g (Fin.last m) a)
        hTailWitness hLastWitness]
      let gTail : ∀ i : Fin m, α i.castSucc → EReal := fun i => g (Fin.castSucc i)
      have hTailFinite : ∀ i : Fin m, ∃ a : α i.castSucc, gTail i a < (⊤ : EReal) := by
        -- The tail family inherits the same finite witnesses.
        intro i
        exact hfinite (Fin.castSucc i)
      rw [show
          (⨅ z : (i : Fin m) → α i.castSucc, ∑ i : Fin m, g (Fin.castSucc i) (z i)) =
            ∑ i : Fin m, (⨅ a : α i.castSucc, g (Fin.castSucc i) a) by
              simpa [gTail] using ih gTail hTailFinite]
      -- Reassemble the tail sum with the last block.
      simp [Fin.sum_univ_castSucc, add_comm]

/-- The infimum of a finite dependent sum of independent extended-real objectives is
the sum of the blockwise infima if each objective has a value below positive infinity.
The family may be empty, and the objectives may take the value negative infinity. -/
theorem EReal.iInf_sum_pi_eq_sum_iInf_of_exists_lt_top
    {ι : Type*} [Fintype ι] {α : ι → Type*} (g : ∀ i, α i → EReal)
    (hfinite : ∀ i, ∃ a, g i a < ⊤) :
    (⨅ z : (i : ι) → α i, ∑ i, g i (z i)) = ∑ i, ⨅ a, g i a := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  calc
    (⨅ z : (i : ι) → α i, ∑ i, g i (z i)) =
        (⨅ z : (j : Fin (Fintype.card ι)) → α (e j), ∑ j, g (e j) (z j)) := by
      refine Equiv.iInf_congr (Equiv.piCongrLeft α e).symm ?_
      intro z
      simpa [e] using Equiv.sum_comp e (fun i : ι => g i (z i))
    _ = ∑ j : Fin (Fintype.card ι), ⨅ a, g (e j) a :=
      iInf_sum_fin_eq_sum_iInf_of_exists_lt_top (fun j => g (e j)) (fun j => hfinite (e j))
    _ = ∑ i, ⨅ a, g i a := Equiv.sum_comp e (fun i : ι => ⨅ a, g i a)
