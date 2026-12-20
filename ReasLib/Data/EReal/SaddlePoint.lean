/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Minimax values and saddle points

For an extended-real payoff of two variables, the maximin value is the
supremum of the row infima and the minimax value is the infimum of the
column suprema. The maximin value is bounded above by the minimax value.

At a saddle point the first coordinate maximizes the payoff with the
second fixed, and the second minimizes it with the first fixed. The
characterization in this file equates these inequalities with attainment
of the maximin and minimax at the two coordinates and equality of both
values with the payoff at the pair.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 36.
-/

@[expose] public section

variable {C D : Type*}

/-- The value `α := sup_{u ∈ C} inf_{v ∈ D} K(u,v)` (the maximin value) for an extended-real function `K`. -/
noncomputable def maximinValue (K : C → D → EReal) : EReal :=
  iSup fun u : C => iInf fun v : D => K u v

/-- The value `β := inf_{v ∈ D} sup_{u ∈ C} K(u,v)` (the minimax value) for an extended-real function `K`. -/
noncomputable def minimaxValue (K : C → D → EReal) : EReal :=
  iInf fun v : D => iSup fun u : C => K u v

/-- For nonempty `C` and `D` and `K : C × D → [-∞, +∞]`, set
`α := sup_{u ∈ C} inf_{v ∈ D} K(u,v)` and `β := inf_{v ∈ D} sup_{u ∈ C} K(u,v)`;
if `α = β`, then this common value is called the minimax value (or saddle-value) of `K`. -/
def IsMinimaxValue (K : C → D → EReal) (x : EReal) : Prop :=
  Nonempty C ∧
    Nonempty D ∧
      maximinValue (C := C) (D := D) K = minimaxValue (C := C) (D := D) K ∧
        x = maximinValue (C := C) (D := D) K

-- Proof sketch: Use the order-theoretic inequality `⨆ u, ⨅ v, K u v ≤ ⨅ v, ⨆ u, K u v`
-- in the complete lattice `EReal`, which follows by comparing both sides against the family
-- of bounds `⨅ v, K u v ≤ ⨆ u, K u v` for each `u` and `v`.
/-- If `K : C × D → [-∞, +∞]` is defined on a nonempty product set, then
`sup_u inf_v K(u,v) ≤ inf_v sup_u K(u,v)`. -/
lemma maximinValue_le_minimaxValue (K : C → D → EReal) (hC : Nonempty C) (hD : Nonempty D) :
    maximinValue (C := C) (D := D) K ≤ minimaxValue (C := C) (D := D) K :=
  iSup_iInf_le_iInf_iSup K

/-- Let `C` and `D` be nonempty sets and `K : C × D → [-∞, +∞]`.
A pair `(u₀, v₀) ∈ C × D` is a saddle point of `K` (maximization in `u ∈ C` and minimization
in `v ∈ D`) if `K u v₀ ≤ K u₀ v₀ ≤ K u₀ v` for all `u : C` and `v : D`.
Equivalently, `v₀` minimizes `v ↦ K u₀ v` on `D` and `u₀` maximizes `u ↦ K u v₀` on `C`,
and if the extrema are attained then `K u₀ v₀` equals both the min and the max. -/
def IsSaddlePoint (K : C → D → EReal) (u₀ : C) (v₀ : D) : Prop :=
  (∀ u : C, K u v₀ ≤ K u₀ v₀) ∧ (∀ v : D, K u₀ v₀ ≤ K u₀ v)

-- Proof sketch: Unfold `IsSaddlePoint` and compare `K u₀ v₀` to the families
-- `iInf (K u ·)` and `iSup (K · v)` using monotonicity of `iSup`/`iInf`. For the
-- “only if” direction, show `maximinValue K = iInf (K u₀ ·)` and
-- `minimaxValue K = iSup (K · v₀)` by bounding each extremum above and below by
-- `K u₀ v₀`; for the converse, use the attainment equalities plus
-- `iInf_le`/`le_iSup` to recover the saddle inequalities.
/-- At a saddle point, the `v`-infimum along the saddle row is the
center value `K u₀ v₀`. -/
lemma IsSaddlePoint.rowInf_eq
    (K : C → D → EReal) (u₀ : C) (v₀ : D)
    (hs : IsSaddlePoint (C := C) (D := D) K u₀ v₀) :
    iInf (fun v : D => K u₀ v) = K u₀ v₀ :=
  by
    rcases hs with ⟨_, hright⟩
    -- The saddle row is minimized at `v₀`, so the infimum equals the center value.
    refine le_antisymm ?_ ?_
    · exact iInf_le (fun v : D => K u₀ v) v₀
    · exact le_iInf hright

/-- At a saddle point, the `u`-supremum along the saddle column is the
center value `K u₀ v₀`. -/
lemma IsSaddlePoint.colSup_eq
    (K : C → D → EReal) (u₀ : C) (v₀ : D)
    (hs : IsSaddlePoint (C := C) (D := D) K u₀ v₀) :
    iSup (fun u : C => K u v₀) = K u₀ v₀ :=
  by
    rcases hs with ⟨hleft, _⟩
    -- The saddle column is maximized at `u₀`, so the supremum equals the center value.
    refine le_antisymm ?_ ?_
    · exact iSup_le hleft
    · exact le_iSup (fun u : C => K u v₀) u₀

/-- At a saddle point, the maximin value is attained at the saddle row
`u₀`. -/
lemma IsSaddlePoint.maximinValue_eq
    (K : C → D → EReal) (u₀ : C) (v₀ : D)
    (hs : IsSaddlePoint (C := C) (D := D) K u₀ v₀) :
    maximinValue (C := C) (D := D) K = iInf (fun v : D => K u₀ v) :=
  by
    have hRow :
        iInf (fun v : D => K u₀ v) = K u₀ v₀ :=
      IsSaddlePoint.rowInf_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
    rcases hs with ⟨hleft, _⟩
    -- Compare the outer supremum against the row infimum at `u₀`.
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      intro u
      calc
        iInf (fun v : D => K u v) ≤ K u v₀ := iInf_le (fun v : D => K u v) v₀
        _ ≤ K u₀ v₀ := hleft u
        _ = iInf (fun v : D => K u₀ v) :=
          hRow.symm
    · exact le_iSup (fun u : C => iInf (fun v : D => K u v)) u₀

/-- At a saddle point, the minimax value is attained at the saddle column
`v₀`. -/
lemma IsSaddlePoint.minimaxValue_eq
    (K : C → D → EReal) (u₀ : C) (v₀ : D)
    (hs : IsSaddlePoint (C := C) (D := D) K u₀ v₀) :
    minimaxValue (C := C) (D := D) K = iSup (fun u : C => K u v₀) :=
  by
    have hCol :
        iSup (fun u : C => K u v₀) = K u₀ v₀ :=
      IsSaddlePoint.colSup_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
    rcases hs with ⟨_, hright⟩
    -- Compare the outer infimum against the column supremum at `v₀`.
    refine le_antisymm ?_ ?_
    · exact iInf_le (fun v : D => iSup (fun u : C => K u v)) v₀
    · refine le_iInf ?_
      intro v
      calc
        iSup (fun u : C => K u v₀) = K u₀ v₀ := hCol
        _ ≤ K u₀ v := hright v
        _ ≤ iSup (fun u : C => K u v) := le_iSup (fun u : C => K u v) u₀

/-- Let `K : C × D → [-∞, +∞]` be an extended-real function on a nonempty
product `C × D`. A point `(u₀, v₀)` is a saddle-point of `K` (maximizing over `C` and
minimizing over `D`) if and only if the supremum in `sup_u inf_v K(u,v)` is attained
at `u₀`, the infimum in `inf_v sup_u K(u,v)` is attained at `v₀`, and these two
extrema are equal. If `(u₀, v₀)` is a saddle-point, the saddle-value of `K` is
`K u₀ v₀`. -/
lemma isSaddlePoint_iff_maximinValue_eq_minimaxValue_and_attained
    (K : C → D → EReal) (u₀ : C) (v₀ : D) :
    IsSaddlePoint (C := C) (D := D) K u₀ v₀ ↔
      (maximinValue (C := C) (D := D) K = iInf fun v : D => K u₀ v) ∧
      (minimaxValue (C := C) (D := D) K = iSup fun u : C => K u v₀) ∧
      maximinValue (C := C) (D := D) K = minimaxValue (C := C) (D := D) K ∧
      K u₀ v₀ = maximinValue (C := C) (D := D) K :=
  by
    constructor
    · intro hs
      -- First identify the saddle row and saddle column extrema with the center value.
      have hRow :
          iInf (fun v : D => K u₀ v) = K u₀ v₀ :=
        IsSaddlePoint.rowInf_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
      have hCol :
          iSup (fun u : C => K u v₀) = K u₀ v₀ :=
        IsSaddlePoint.colSup_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
      -- Then show the global maximin and minimax values are attained at `(u₀, v₀)`.
      have hMax :
          maximinValue (C := C) (D := D) K = iInf (fun v : D => K u₀ v) :=
        IsSaddlePoint.maximinValue_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
      have hMin :
          minimaxValue (C := C) (D := D) K = iSup (fun u : C => K u v₀) :=
        IsSaddlePoint.minimaxValue_eq (K := K) (u₀ := u₀) (v₀ := v₀) hs
      refine ⟨hMax, hMin, ?_, ?_⟩
      · -- Both extrema equal the common center value `K u₀ v₀`.
        calc
          maximinValue (C := C) (D := D) K = iInf (fun v : D => K u₀ v) := hMax
          _ = K u₀ v₀ := hRow
          _ = iSup (fun u : C => K u v₀) := hCol.symm
          _ = minimaxValue (C := C) (D := D) K := hMin.symm
      · -- The saddle value itself is the common maximin value.
        calc
          K u₀ v₀ = iInf (fun v : D => K u₀ v) := hRow.symm
          _ = maximinValue (C := C) (D := D) K := hMax.symm
    · rintro ⟨hMax, hMin, hEq, hCenter⟩
      refine ⟨?_, ?_⟩
      · intro u
        -- Rewrite through the attained minimax value to recover the left saddle inequality.
        calc
          K u v₀ ≤ iSup (fun u' : C => K u' v₀) := le_iSup (fun u' : C => K u' v₀) u
          _ = minimaxValue (C := C) (D := D) K := hMin.symm
          _ = maximinValue (C := C) (D := D) K := hEq.symm
          _ = K u₀ v₀ := hCenter.symm
      · intro v
        -- Rewrite through the attained maximin value to recover the right saddle inequality.
        calc
          K u₀ v₀ = maximinValue (C := C) (D := D) K := hCenter
          _ = iInf (fun v' : D => K u₀ v') := hMax
          _ ≤ K u₀ v := iInf_le (fun v' : D => K u₀ v') v

end
