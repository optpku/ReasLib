/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import ReasLib.Data.EReal.SaddlePoint

/-!
# Effective domains of extended-real saddle functions

The first effective domain consists of rows with infimum above negative
infinity, and the second consists of columns with supremum below positive
infinity. With the prescribed infinite boundary values, restricting to
their product preserves maximin and minimax values and saddle points.
Saddle points have finite payoffs. Payoffs with the same effective
domains and the same values on their product have the same saddle
values and saddle points under these boundary conditions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 36.
-/

@[expose] public section

/-- The first domain `dom₁ K` of an extended-real saddle function `K(u,v)`, defined as the set of
points `u` where `inf_v K(u,v) > -∞`. -/
noncomputable def saddleDom1 {U V : Type*} (K : U → V → EReal) : Set U :=
  {u | (⊥ : EReal) < iInf fun v : V => K u v}

/-- The second domain `dom₂ K` of an extended-real saddle function `K(u,v)`, defined as the set of
points `v` where `sup_u K(u,v) < +∞`. -/
noncomputable def saddleDom2 {U V : Type*} (K : U → V → EReal) : Set V :=
  {v | (iSup fun u : U => K u v) < (⊤ : EReal)}

/-- The effective saddle domains of `K` are nonempty, with `K u v = ⊥` on
`(dom₁ K)ᶜ × dom₂ K` and `K u v = ⊤` on `dom₁ K × (dom₂ K)ᶜ`. -/
def HasSaddleDomBoundaryBehavior {U V : Type*} (K : U → V → EReal) : Prop :=
  (saddleDom1 (U := U) (V := V) K).Nonempty ∧
    (saddleDom2 (U := U) (V := V) K).Nonempty ∧
      (∀ u : U, ∀ v : V,
          u ∉ saddleDom1 (U := U) (V := V) K → v ∈ saddleDom2 (U := U) (V := V) K →
            K u v = (⊥ : EReal)) ∧
        (∀ u : U, ∀ v : V,
          u ∈ saddleDom1 (U := U) (V := V) K → v ∉ saddleDom2 (U := U) (V := V) K →
            K u v = (⊤ : EReal))

/-- For each `v ∈ dom₂ K`, the hypograph of `K · v` is closed and convex and the
slice has a value above `⊥`. For each `u ∈ dom₁ K`, the epigraph of `K u ·` is closed and
convex and the slice has a value below `⊤`. -/
def IsClosedProperConcaveConvexCore {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (K : U → V → EReal) : Prop :=
  (∀ v, v ∈ saddleDom2 (U := U) (V := V) K →
      IsClosed {p : U × ℝ | (p.2 : EReal) ≤ K p.1 v}) ∧
    (∀ v, v ∈ saddleDom2 (U := U) (V := V) K →
      Convex ℝ {p : U × ℝ | (p.2 : EReal) ≤ K p.1 v}) ∧
      (∀ v, v ∈ saddleDom2 (U := U) (V := V) K → ∃ u : U, (⊥ : EReal) < K u v) ∧
        (∀ u, u ∈ saddleDom1 (U := U) (V := V) K →
          IsClosed {p : V × ℝ | K u p.1 ≤ (p.2 : EReal)}) ∧
          (∀ u, u ∈ saddleDom1 (U := U) (V := V) K →
            Convex ℝ {p : V × ℝ | K u p.1 ≤ (p.2 : EReal)}) ∧
            (∀ u, u ∈ saddleDom1 (U := U) (V := V) K → ∃ v : V, K u v < (⊤ : EReal))

/-- A closed proper concave-convex payoff has nonempty effective domains and the
signed-infinity boundary values, together with the closedness, convexity, and properness
conditions on slices indexed by those domains. -/
def IsClosedProperConcaveConvex {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (K : U → V → EReal) : Prop :=
  HasSaddleDomBoundaryBehavior (U := U) (V := V) K ∧ IsClosedProperConcaveConvexCore (U := U) (V := V) K

/-- Under the saddle-domain boundary conditions, restricting the row at
`u ∈ dom₁ K` to `dom₂ K` preserves its infimum. -/
lemma iInf_eq_iInf_saddleDom2_of_mem_saddleDom1
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hbdry : HasSaddleDomBoundaryBehavior K)
    (u : Fin m → ℝ) (hu : u ∈ saddleDom1 K) :
    iInf (fun v : Fin n → ℝ => K u v) =
      iInf (fun v : {v // v ∈ saddleDom2 K} => K u v) :=
  by
    classical
    rcases hbdry with ⟨_, _, _, hTopStrip⟩
    -- Off-domain columns contribute only `⊤`, so the row infimum is unchanged.
    refine le_antisymm ?_ ?_
    · refine le_iInf ?_
      intro v
      simpa using (iInf_le (fun w : Fin n → ℝ => K u w) v.1)
    · refine le_iInf ?_
      intro v
      by_cases hv : v ∈ saddleDom2 K
      · simpa using
          (iInf_le (fun w : {v // v ∈ saddleDom2 K} => K u w) ⟨v, hv⟩)
      · have hleTop : (iInf fun w : {v // v ∈ saddleDom2 K} => K u w) ≤ (⊤ : EReal) := le_top
        simpa [hTopStrip u v hu hv] using hleTop

/-- Outside `dom₁ K`, the row infimum is exactly `-∞`. -/
private lemma rowInf_eq_bot_of_not_mem_saddleDom1
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (hu : u ∉ saddleDom1 K) :
    iInf (fun v : Fin n → ℝ => K u v) = (⊥ : EReal) :=
  by
    -- Negating the definition of `dom₁ K` forces the row infimum down to `⊥`.
    have hle : iInf (fun v : Fin n → ℝ => K u v) ≤ (⊥ : EReal) := by
      have hnot : ¬ ((⊥ : EReal) < iInf (fun v : Fin n → ℝ => K u v)) := by
        simpa [saddleDom1] using hu
      exact not_lt.mp hnot
    exact le_antisymm hle bot_le

/-- Under the saddle-domain boundary conditions, restricting the column at
`v ∈ dom₂ K` to `dom₁ K` preserves its supremum. -/
lemma iSup_eq_iSup_saddleDom1_of_mem_saddleDom2
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hbdry : HasSaddleDomBoundaryBehavior K)
    (v : Fin n → ℝ) (hv : v ∈ saddleDom2 K) :
    iSup (fun u : Fin m → ℝ => K u v) =
      iSup (fun u : {u // u ∈ saddleDom1 K} => K u v) :=
  by
    classical
    rcases hbdry with ⟨_, _, hBotStrip, _⟩
    -- Off-domain rows contribute only `⊥`, so the column supremum is unchanged.
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      intro u
      by_cases hu : u ∈ saddleDom1 K
      · simpa using
          (le_iSup (fun w : {u // u ∈ saddleDom1 K} => K w v) ⟨u, hu⟩)
      · have hbotLe : (⊥ : EReal) ≤ iSup (fun w : {u // u ∈ saddleDom1 K} => K w v) := bot_le
        simpa [hBotStrip u v hu hv] using hbotLe
    · refine iSup_le ?_
      intro u
      exact le_iSup (fun w : Fin m → ℝ => K w v) u.1

/-- Outside `dom₂ K`, the column supremum is exactly `+∞`. -/
private lemma colSup_eq_top_of_not_mem_saddleDom2
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (v : Fin n → ℝ) (hv : v ∉ saddleDom2 K) :
    iSup (fun u : Fin m → ℝ => K u v) = (⊤ : EReal) :=
  by
    -- Negating the definition of `dom₂ K` forces the column supremum up to `⊤`.
    have hge : (⊤ : EReal) ≤ iSup (fun u : Fin m → ℝ => K u v) := by
      have hnot : ¬ (iSup (fun u : Fin m → ℝ => K u v) < (⊤ : EReal)) := by
        simpa [saddleDom2] using hv
      exact not_lt.mp hnot
    exact le_antisymm le_top hge

/-- Under the saddle-domain boundary conditions, restricting a payoff to its
two effective domains preserves its maximin value. -/
lemma maximinValue_eq_restrict_saddleDom
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hbdry : HasSaddleDomBoundaryBehavior K) :
    maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
      maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
        (fun u v => K u v) :=
  by
    classical
    unfold maximinValue
    -- Outside `dom₁ K`, the row infimum is `⊥`, so only rows in `dom₁ K` matter.
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      intro u
      by_cases hu : u ∈ saddleDom1 K
      · calc
          (iInf fun v : Fin n → ℝ => K u v) =
              iInf (fun v : {v // v ∈ saddleDom2 K} => K u v) :=
            iInf_eq_iInf_saddleDom2_of_mem_saddleDom1
              (K := K) (hbdry := hbdry) (u := u) hu
          _ ≤ iSup (fun w : {u // u ∈ saddleDom1 K} =>
                iInf (fun v : {v // v ∈ saddleDom2 K} => K w v)) :=
            le_iSup
              (fun w : {u // u ∈ saddleDom1 K} =>
                iInf (fun v : {v // v ∈ saddleDom2 K} => K w v))
              ⟨u, hu⟩
      · calc
          (iInf fun v : Fin n → ℝ => K u v) = (⊥ : EReal) :=
            rowInf_eq_bot_of_not_mem_saddleDom1
              (K := K) (u := u) hu
          _ ≤ iSup (fun w : {u // u ∈ saddleDom1 K} =>
                iInf (fun v : {v // v ∈ saddleDom2 K} => K w v)) := bot_le
    · refine iSup_le ?_
      intro u
      calc
        (iInf fun v : {v // v ∈ saddleDom2 K} => K u v) =
            iInf (fun v : Fin n → ℝ => K u.1 v) := by
          simpa using
            (iInf_eq_iInf_saddleDom2_of_mem_saddleDom1
              (K := K) (hbdry := hbdry) (u := u.1) u.2).symm
        _ ≤ iSup (fun w : Fin m → ℝ => iInf (fun v : Fin n → ℝ => K w v)) :=
          le_iSup (fun w : Fin m → ℝ => iInf (fun v : Fin n → ℝ => K w v)) u.1

/-- Under the saddle-domain boundary conditions, restricting a payoff to its
two effective domains preserves its minimax value. -/
lemma minimaxValue_eq_restrict_saddleDom
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hbdry : HasSaddleDomBoundaryBehavior K) :
    minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
      minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
        (fun u v => K u v) :=
  by
    classical
    unfold minimaxValue
    -- Outside `dom₂ K`, the column supremum is `⊤`, so only columns in `dom₂ K` matter.
    refine le_antisymm ?_ ?_
    · refine le_iInf ?_
      intro v
      calc
        (iInf fun w : Fin n → ℝ => iSup (fun u : Fin m → ℝ => K u w)) ≤
            iSup (fun u : Fin m → ℝ => K u v.1) :=
          iInf_le (fun w : Fin n → ℝ => iSup (fun u : Fin m → ℝ => K u w)) v.1
        _ = iSup (fun u : {u // u ∈ saddleDom1 K} => K u v) := by
          simpa using
            iSup_eq_iSup_saddleDom1_of_mem_saddleDom2
              (K := K) (hbdry := hbdry) (v := v.1) v.2
    · refine le_iInf ?_
      intro v
      by_cases hv : v ∈ saddleDom2 K
      · calc
          (iInf fun w : {v // v ∈ saddleDom2 K} =>
              iSup (fun u : {u // u ∈ saddleDom1 K} => K u w)) ≤
            iSup (fun u : {u // u ∈ saddleDom1 K} => K u v) :=
            iInf_le
              (fun w : {v // v ∈ saddleDom2 K} =>
                iSup (fun u : {u // u ∈ saddleDom1 K} => K u w))
              ⟨v, hv⟩
        _ = iSup (fun u : Fin m → ℝ => K u v) := by
          simpa using
            (iSup_eq_iSup_saddleDom1_of_mem_saddleDom2
              (K := K) (hbdry := hbdry) (v := v) hv).symm
      · calc
          (iInf fun w : {v // v ∈ saddleDom2 K} =>
              iSup (fun u : {u // u ∈ saddleDom1 K} => K u w)) ≤ (⊤ : EReal) := le_top
          _ = iSup (fun u : Fin m → ℝ => K u v) := by
            simpa using
              (colSup_eq_top_of_not_mem_saddleDom2
                (K := K) (v := v) hv).symm

/-- Under the saddle-domain boundary conditions, ambient saddle points are exactly subtype saddle
points on `dom₁ K × dom₂ K`, and the ambient point lies in both projected domains. -/
lemma isSaddlePoint_iff_restrict_saddleDom
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hbdry : HasSaddleDomBoundaryBehavior K)
    (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) :
    IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ ↔
      ∃ (hu₀ : u₀ ∈ saddleDom1 K) (hv₀ : v₀ ∈ saddleDom2 K),
        IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
          (fun u v => K u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ :=
  by
    rcases hbdry with ⟨hDom1NE, hDom2NE, hBotStrip, hTopStrip⟩
    constructor
    · intro hs
      rcases hDom1NE with ⟨uC, huC⟩
      rcases hDom2NE with ⟨vD, hvD⟩
      rcases hs with ⟨hleft, hright⟩
      have hu₀ : u₀ ∈ saddleDom1 K := by
        by_contra hu₀
        -- If `u₀ ∉ dom₁ K`, then the center is forced to `⊥`, contradicting an in-domain row.
        have hCenterBot : K u₀ v₀ = (⊥ : EReal) := by
          have hle : K u₀ v₀ ≤ K u₀ vD := hright vD
          refine le_antisymm ?_ bot_le
          simpa [hBotStrip u₀ vD hu₀ hvD] using hle
        have hrowLt : (⊥ : EReal) < iInf (fun v : Fin n → ℝ => K uC v) := by
          simpa [saddleDom1] using huC
        have hrowLe : iInf (fun v : Fin n → ℝ => K uC v) ≤ K u₀ v₀ := by
          calc
            iInf (fun v : Fin n → ℝ => K uC v) ≤ K uC v₀ := iInf_le (fun v : Fin n → ℝ => K uC v) v₀
            _ ≤ K u₀ v₀ := hleft uC
        have hcontra : (⊥ : EReal) < (⊥ : EReal) := by
          exact lt_of_lt_of_le hrowLt (by simpa [hCenterBot] using hrowLe)
        exact (lt_irrefl (⊥ : EReal)) hcontra
      have hv₀ : v₀ ∈ saddleDom2 K := by
        by_contra hv₀
        -- If `v₀ ∉ dom₂ K`, then the center is forced to `⊤`, contradicting an in-domain column.
        have hCenterTop : K u₀ v₀ = (⊤ : EReal) := by
          have hge : K uC v₀ ≤ K u₀ v₀ := hleft uC
          refine le_antisymm le_top ?_
          simpa [hTopStrip uC v₀ huC hv₀] using hge
        have hcolLt : iSup (fun u : Fin m → ℝ => K u vD) < (⊤ : EReal) := by
          simpa [saddleDom2] using hvD
        have htopLe : (⊤ : EReal) ≤ iSup (fun u : Fin m → ℝ => K u vD) := by
          calc
            (⊤ : EReal) = K u₀ v₀ := hCenterTop.symm
            _ ≤ K u₀ vD := hright vD
            _ ≤ iSup (fun u : Fin m → ℝ => K u vD) :=
              le_iSup (fun u : Fin m → ℝ => K u vD) u₀
        exact (not_lt_of_ge htopLe) hcolLt
      refine ⟨hu₀, hv₀, ?_⟩
      refine ⟨?_, ?_⟩
      · intro u
        -- Once the center lies in `dom₁ K × dom₂ K`, the left saddle inequality restricts directly.
        simpa using hleft u.1
      · intro v
        -- The right saddle inequality restricts in the same way.
        simpa using hright v.1
    · rintro ⟨hu₀, hv₀, hs⟩
      rcases hs with ⟨hleft, hright⟩
      refine ⟨?_, ?_⟩
      · intro u
        by_cases hu : u ∈ saddleDom1 K
        · -- On-domain rows reduce to the subtype saddle inequality.
          simpa using hleft ⟨u, hu⟩
        · -- Off-domain rows contribute `⊥`, so the left inequality is automatic.
          calc
            K u v₀ = (⊥ : EReal) := hBotStrip u v₀ hu hv₀
            _ ≤ K u₀ v₀ := bot_le
      · intro v
        by_cases hv : v ∈ saddleDom2 K
        · -- On-domain columns reduce to the subtype saddle inequality.
          simpa using hright ⟨v, hv⟩
        · -- Off-domain columns contribute `⊤`, so the right inequality is automatic.
          calc
            K u₀ v₀ ≤ (⊤ : EReal) := le_top
            _ = K u₀ v := (hTopStrip u₀ v hu₀ hv).symm

/-- For a closed proper concave-convex function on `ℝ^m × ℝ^n`, restriction to
`dom₁ K × dom₂ K` preserves maximin and minimax values, saddle-values, and saddle-points. -/
theorem saddleDom_restriction
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hK : IsClosedProperConcaveConvex K) :
    maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
        maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
          (fun u v => K u v) ∧
      minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
          minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
            (fun u v => K u v) ∧
        (∀ x : EReal,
          IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ↔
            IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) x) ∧
          (∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
            IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ ↔
              ∃ (hu₀ : u₀ ∈ saddleDom1 K) (hv₀ : v₀ ∈ saddleDom2 K),
                IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                  (fun u v => K u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩) :=
  by
    have hbdry : HasSaddleDomBoundaryBehavior K := hK.1
    have hDom1NE : (saddleDom1 K).Nonempty := hbdry.1
    have hDom2NE : (saddleDom2 K).Nonempty := hbdry.2.1
    have hMax :
        maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
          maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
            (fun u v => K u v) :=
      maximinValue_eq_restrict_saddleDom
        (K := K) (hbdry := hbdry)
    have hMin :
        minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
          minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
            (fun u v => K u v) :=
      minimaxValue_eq_restrict_saddleDom
        (K := K) (hbdry := hbdry)
    have hSaddle :
        ∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
          IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ ↔
            ∃ (hu₀ : u₀ ∈ saddleDom1 K) (hv₀ : v₀ ∈ saddleDom2 K),
              IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                (fun u v => K u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ :=
      fun u₀ v₀ =>
        isSaddlePoint_iff_restrict_saddleDom
          (K := K) (hbdry := hbdry) (u₀ := u₀) (v₀ := v₀)
    have hMinimax :
        ∀ x : EReal,
          IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ↔
            IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) x :=
      by
        intro x
        constructor
        · rintro ⟨_, _, hEq, hx⟩
          rcases hDom1NE with ⟨uC, huC⟩
          rcases hDom2NE with ⟨vD, hvD⟩
          -- Rewrite the two extremal values after restricting to `dom₁ K × dom₂ K`.
          refine ⟨⟨⟨uC, huC⟩⟩, ⟨⟨vD, hvD⟩⟩, ?_, ?_⟩
          · calc
              maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                  (fun u v => K u v) =
                  maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K := hMax.symm
              _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K := hEq
              _ = minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                    (fun u v => K u v) := hMin
          · calc
              x = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K := hx
              _ = maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                    (fun u v => K u v) := hMax
        · rintro ⟨_, _, hEq, hx⟩
          -- The ambient function spaces are nonempty, so the predicate rewrites back directly.
          refine ⟨inferInstance, inferInstance, ?_, ?_⟩
          · calc
              maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K =
                  maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                    (fun u v => K u v) := hMax
              _ = minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                    (fun u v => K u v) := hEq
              _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K := hMin.symm
          · calc
              x = maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                    (fun u v => K u v) := hx
              _ = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K := hMax.symm
    -- Combine the maximin/minimax rewrites with the saddle-point transport equivalence.
    exact ⟨hMax, hMin, hMinimax, hSaddle⟩

/-- The domain `dom K` of an extended-real saddle function `K(u,v)`, defined as the product
`dom₁ K × dom₂ K`. -/
noncomputable def saddleDom {U V : Type*} (K : U → V → EReal) : Set (U × V) :=
  saddleDom1 (U := U) (V := V) K ×ˢ saddleDom2 (U := U) (V := V) K

/-- Every saddle point of a closed proper concave-convex function lies in `dom K`, and its
center value is neither `-∞` nor `+∞`. -/
lemma IsSaddlePoint.mem_saddleDom_and_finite
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hK : IsClosedProperConcaveConvex K)
    {u₀ : Fin m → ℝ} {v₀ : Fin n → ℝ}
    (hsuv : IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀) :
    (u₀, v₀) ∈ saddleDom (U := (Fin m → ℝ)) (V := (Fin n → ℝ)) K ∧
      K u₀ v₀ ≠ (⊥ : EReal) ∧ K u₀ v₀ ≠ (⊤ : EReal) :=
  by
    rcases saddleDom_restriction (K := K) hK with
      ⟨_, _, _, hSaddle⟩
    rcases (hSaddle u₀ v₀).mp hsuv with ⟨hu₀, hv₀, hsSubtype⟩
    have hSubtypeData :=
      (isSaddlePoint_iff_maximinValue_eq_minimaxValue_and_attained
        (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
        (fun u v => K u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩).mp hsSubtype
    rcases hSubtypeData with ⟨hSubtypeMax, hSubtypeMin, hSubtypeEq, hCenterSubtype⟩
    have hRowRestr :
        iInf (fun v : Fin n → ℝ => K u₀ v) =
          iInf (fun v : {v // v ∈ saddleDom2 K} => K u₀ v) :=
      iInf_eq_iInf_saddleDom2_of_mem_saddleDom1
        (K := K) (hbdry := hK.1) (u := u₀) hu₀
    have hColRestr :
        iSup (fun u : Fin m → ℝ => K u v₀) =
          iSup (fun u : {u // u ∈ saddleDom1 K} => K u v₀) :=
      iSup_eq_iSup_saddleDom1_of_mem_saddleDom2
        (K := K) (hbdry := hK.1) (v := v₀) hv₀
    -- Rewrite the subtype saddle row back to the ambient row.
    have hCenter_eq_rowInf :
        K u₀ v₀ = iInf (fun v : Fin n → ℝ => K u₀ v) := by
      calc
        K u₀ v₀ =
            maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) := hCenterSubtype
        _ = iInf (fun v : {v // v ∈ saddleDom2 K} => K u₀ v) := hSubtypeMax
        _ = iInf (fun v : Fin n → ℝ => K u₀ v) := hRowRestr.symm
    -- Rewrite the subtype saddle column back to the ambient column.
    have hCenter_eq_colSup :
        K u₀ v₀ = iSup (fun u : Fin m → ℝ => K u v₀) := by
      calc
        K u₀ v₀ =
            maximinValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) := hCenterSubtype
        _ =
            minimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) := hSubtypeEq
        _ = iSup (fun u : {u // u ∈ saddleDom1 K} => K u v₀) := hSubtypeMin
        _ = iSup (fun u : Fin m → ℝ => K u v₀) := hColRestr.symm
    have hbot_lt_rowInf : (⊥ : EReal) < iInf (fun v : Fin n → ℝ => K u₀ v) := by
      simpa [saddleDom1] using hu₀
    have hcolSup_lt_top : iSup (fun u : Fin m → ℝ => K u v₀) < (⊤ : EReal) := by
      simpa [saddleDom2] using hv₀
    -- The domain conditions turn into strict bounds on the center value.
    have hbot_lt_center : (⊥ : EReal) < K u₀ v₀ := by
      simpa [hCenter_eq_rowInf] using hbot_lt_rowInf
    have hcenter_lt_top : K u₀ v₀ < (⊤ : EReal) := by
      simpa [hCenter_eq_colSup] using hcolSup_lt_top
    refine ⟨?_, ne_of_gt hbot_lt_center, ne_of_lt hcenter_lt_top⟩
    -- Membership in `dom K` is exactly membership in the two projected domains.
    simpa [saddleDom] using And.intro hu₀ hv₀

/-- A saddle point of a closed proper concave-convex function furnishes a minimax value
that is neither `-∞` nor `+∞`. -/
lemma exists_finite_minimaxValue_of_exists_saddlePoint
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hK : IsClosedProperConcaveConvex K)
    (hs : ∃ u₀ v₀, IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀) :
    ∃ x : EReal,
      IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ∧
        x ≠ (⊥ : EReal) ∧ x ≠ (⊤ : EReal) :=
  by
    rcases hs with ⟨u₀, v₀, hsuv⟩
    have hFiniteCenter :=
      IsSaddlePoint.mem_saddleDom_and_finite
        (K := K) (hK := hK) hsuv
    rcases hFiniteCenter with ⟨_, hneBot, hneTop⟩
    have hSaddleData :=
      (isSaddlePoint_iff_maximinValue_eq_minimaxValue_and_attained
        (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀).mp hsuv
    rcases hSaddleData with ⟨_, _, hEq, hCenter⟩
    -- The saddle-point characterization packages the center value of a saddle point as the minimax value.
    refine ⟨K u₀ v₀, ?_, hneBot, hneTop⟩
    exact ⟨inferInstance, inferInstance, hEq, hCenter⟩

/-- If a closed proper concave-convex function has a saddle point, every saddle point lies
in `dom K` with finite center value, and the function has a finite saddle-value. -/
theorem saddlePoint_mem_saddleDom_and_value_finite
    {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hK : IsClosedProperConcaveConvex K)
    (hs : ∃ u₀ v₀, IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀) :
    (∀ {u₀ : Fin m → ℝ} {v₀ : Fin n → ℝ},
        IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ →
          (u₀, v₀) ∈ saddleDom (U := (Fin m → ℝ)) (V := (Fin n → ℝ)) K ∧
            K u₀ v₀ ≠ (⊥ : EReal) ∧ K u₀ v₀ ≠ (⊤ : EReal)) ∧
      (∃ x : EReal,
        IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ∧
          x ≠ (⊥ : EReal) ∧ x ≠ (⊤ : EReal)) :=
  by
    constructor
    · intro u₀ v₀ hsuv
      -- Domain restriction puts every saddle point inside `dom K`, and its center value is finite.
      exact IsSaddlePoint.mem_saddleDom_and_finite
        (K := K) (hK := hK) hsuv
    · -- Choosing one saddle point produces the finite minimax value of the function.
      exact exists_finite_minimaxValue_of_exists_saddlePoint
        (K := K) (hK := hK) hs

/-- Two extended-real saddle functions `K` and `L` are *equivalent* if they have the same projected
domains `dom₁` and `dom₂`, satisfy the `±∞` boundary-value behavior on these domains, and agree on
`dom₁ × dom₂`. -/
def EquivalentSaddleFunctions {U V : Type*} (K L : U → V → EReal) : Prop :=
  HasSaddleDomBoundaryBehavior (U := U) (V := V) K ∧
    HasSaddleDomBoundaryBehavior (U := U) (V := V) L ∧
      saddleDom1 (U := U) (V := V) K = saddleDom1 (U := U) (V := V) L ∧
        saddleDom2 (U := U) (V := V) K = saddleDom2 (U := U) (V := V) L ∧
          ∀ u : U, ∀ v : V,
            u ∈ saddleDom1 (U := U) (V := V) K →
              v ∈ saddleDom2 (U := U) (V := V) K → K u v = L u v

/-- Kernels agreeing on `dom₁ K × dom₂ K` have equal restrictions to these subtype domains. -/
private lemma restrictedKernel_eq_of_eqOn
    {m n : ℕ} {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hAgree :
      ∀ u : Fin m → ℝ, ∀ v : Fin n → ℝ,
        u ∈ saddleDom1 K → v ∈ saddleDom2 K → K u v = L u v) :
    (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => K u v) =
      (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => L u v) :=
  by
    -- On the common subtype domain, the two kernels agree pointwise by the defining hypothesis.
    funext u v
    exact hAgree u.1 v.1 u.2 v.2

/-- Under the saddle-domain boundary conditions, the ambient minimax-value predicate
is equivalent to the minimax-value predicate on `dom₁ K × dom₂ K`. -/
lemma isMinimaxValue_iff_restrict_saddleDom
    {m n : ℕ} (M : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hM : HasSaddleDomBoundaryBehavior M) (x : EReal) :
    IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M x ↔
      IsMinimaxValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
        (fun u v => M u v) x :=
  by
    have hDom1NE : (saddleDom1 M).Nonempty := hM.1
    have hDom2NE : (saddleDom2 M).Nonempty := hM.2.1
    have hMax :
        maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M =
          maximinValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
            (fun u v => M u v) :=
      maximinValue_eq_restrict_saddleDom (K := M) (hbdry := hM)
    have hMin :
        minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M =
          minimaxValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
            (fun u v => M u v) :=
      minimaxValue_eq_restrict_saddleDom (K := M) (hbdry := hM)
    constructor
    · rintro ⟨_, _, hEq, hx⟩
      rcases hDom1NE with ⟨uM, huM⟩
      rcases hDom2NE with ⟨vM, hvM⟩
      -- Restrict the ambient maximin and minimax identities to the subtype domain.
      refine ⟨⟨uM, huM⟩, ⟨vM, hvM⟩, ?_, ?_⟩
      · calc
          maximinValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
              (fun u v => M u v) =
              maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M := hMax.symm
          _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M := hEq
          _ = minimaxValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
                (fun u v => M u v) := hMin
      · calc
          x = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M := hx
          _ = maximinValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
                (fun u v => M u v) := hMax
    · rintro ⟨_, _, hEq, hx⟩
      -- The ambient function spaces are nonempty, so the restricted statement lifts back directly.
      refine ⟨inferInstance, inferInstance, ?_, ?_⟩
      · calc
          maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M =
              maximinValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
                (fun u v => M u v) := hMax
          _ = minimaxValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
                (fun u v => M u v) := hEq
          _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M := hMin.symm
      · calc
          x = maximinValue (C := {u // u ∈ saddleDom1 M}) (D := {v // v ∈ saddleDom2 M})
                (fun u v => M u v) := hx
          _ = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) M := hMax.symm

/-- On fixed projected subtype domains, equal restricted kernels have the same saddle-point
predicate. -/
private lemma restrictedSaddlePoint_iff_of_kernel_eq
    {m n : ℕ} {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hEq :
      (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => K u v) =
        (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => L u v)) :
    ∀ (u₀ : {u // u ∈ saddleDom1 K}) (v₀ : {v // v ∈ saddleDom2 K}),
      IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
          (fun u v => K u v) u₀ v₀ ↔
        IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
          (fun u v => L u v) u₀ v₀ :=
  by
    intro u₀ v₀
    have hPoint :
        ∀ u : {u // u ∈ saddleDom1 K}, ∀ v : {v // v ∈ saddleDom2 K}, K u v = L u v := by
      intro u v
      exact congrFun (congrFun hEq u) v
    constructor
    · rintro ⟨hLeft, hRight⟩
      refine ⟨?_, ?_⟩
      · intro u
        -- Rewrite both endpoints of the left saddle inequality using the common restricted kernel.
        calc
          L u v₀ = K u v₀ := (hPoint u v₀).symm
          _ ≤ K u₀ v₀ := hLeft u
          _ = L u₀ v₀ := hPoint u₀ v₀
      · intro v
        -- Rewrite both endpoints of the right saddle inequality in the same way.
        calc
          L u₀ v₀ = K u₀ v₀ := (hPoint u₀ v₀).symm
          _ ≤ K u₀ v := hRight v
          _ = L u₀ v := hPoint u₀ v
    · rintro ⟨hLeft, hRight⟩
      refine ⟨?_, ?_⟩
      · intro u
        -- The reverse implication follows by the same pointwise rewrites.
        calc
          K u v₀ = L u v₀ := hPoint u v₀
          _ ≤ L u₀ v₀ := hLeft u
          _ = K u₀ v₀ := (hPoint u₀ v₀).symm
      · intro v
        calc
          K u₀ v₀ = L u₀ v₀ := hPoint u₀ v₀
          _ ≤ L u₀ v := hRight v
          _ = K u₀ v := (hPoint u₀ v).symm

/-- Changing subtype domains by equal sets preserves the restricted minimax-value predicate. -/
private lemma restrictedIsMinimaxValue_iff_of_domain_eq
    {m n : ℕ} (M : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    {S S' : Set (Fin m → ℝ)} {T T' : Set (Fin n → ℝ)}
    (hS : S = S') (hT : T = T') (x : EReal) :
    IsMinimaxValue (C := {u // u ∈ S}) (D := {v // v ∈ T}) (fun u v => M u v) x ↔
      IsMinimaxValue (C := {u // u ∈ S'}) (D := {v // v ∈ T'}) (fun u v => M u v) x :=
  by
    -- Once the two domain sets are identified, the restricted predicate is definitionally the same.
    cases hS
    cases hT
    rfl

/-- Changing subtype domains by equal sets preserves the existential restricted saddle-point
statement with its membership witnesses. -/
private lemma restrictedSaddlePointExists_iff_of_domain_eq
    {m n : ℕ} (M : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    {S S' : Set (Fin m → ℝ)} {T T' : Set (Fin n → ℝ)}
    (hS : S = S') (hT : T = T') (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) :
    (∃ (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ T),
        IsSaddlePoint (C := {u // u ∈ S}) (D := {v // v ∈ T})
          (fun u v => M u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩) ↔
      (∃ (hu₀ : u₀ ∈ S') (hv₀ : v₀ ∈ T'),
        IsSaddlePoint (C := {u // u ∈ S'}) (D := {v // v ∈ T'})
          (fun u v => M u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩) :=
  by
    -- The witness package only depends on the subtype domains up to equality.
    cases hS
    cases hT
    rfl

/-- Equivalent saddle functions on `ℝ^m × ℝ^n` have the same saddle-values and saddle-points. -/
theorem EquivalentSaddleFunctions.minimaxValue_and_saddlePoint_iff
    {m n : ℕ} {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hKL : EquivalentSaddleFunctions (U := (Fin m → ℝ)) (V := (Fin n → ℝ)) K L) :
    (∀ x : EReal,
        IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ↔
          IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) L x) ∧
      (∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
        IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ ↔
          IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) L u₀ v₀) :=
  by
    rcases hKL with ⟨hKbdry, hLbdry, hDom1, hDom2, hAgree⟩
    have hRestrictedEq :
        (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => K u v) =
          (fun u : {u // u ∈ saddleDom1 K} => fun v : {v // v ∈ saddleDom2 K} => L u v) :=
      restrictedKernel_eq_of_eqOn (K := K) (L := L) hAgree
    have hMinimaxK :
        ∀ x : EReal,
          IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K x ↔
            IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) x :=
      fun x =>
        isMinimaxValue_iff_restrict_saddleDom
          (M := K) (hM := hKbdry) (x := x)
    have hMinimaxL :
        ∀ x : EReal,
          IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) L x ↔
            IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => L u v) x :=
      by
        intro x
        -- Rewrite `L`'s subtype domains to the common domains coming from `K`.
        exact
          (isMinimaxValue_iff_restrict_saddleDom
            (M := L) (hM := hLbdry) (x := x)).trans
            (restrictedIsMinimaxValue_iff_of_domain_eq
              (M := L) (S := saddleDom1 L) (S' := saddleDom1 K)
              (T := saddleDom2 L) (T' := saddleDom2 K)
              (hS := hDom1.symm) (hT := hDom2.symm) (x := x))
    have hRestrictedMinimax :
        ∀ x : EReal,
          IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) x ↔
            IsMinimaxValue (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => L u v) x :=
      by
        intro x
        -- The restricted minimax predicate depends only on the common restricted kernel.
        simp [IsMinimaxValue, hRestrictedEq]
    have hSaddleK :
        ∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
          IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) K u₀ v₀ ↔
            ∃ (hu₀ : u₀ ∈ saddleDom1 K) (hv₀ : v₀ ∈ saddleDom2 K),
              IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                (fun u v => K u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ :=
      fun u₀ v₀ =>
        isSaddlePoint_iff_restrict_saddleDom
          (K := K) (hbdry := hKbdry) (u₀ := u₀) (v₀ := v₀)
    have hSaddleL :
        ∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
          IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ)) L u₀ v₀ ↔
            ∃ (hu₀ : u₀ ∈ saddleDom1 K) (hv₀ : v₀ ∈ saddleDom2 K),
              IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
                (fun u v => L u v) ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ :=
      by
        intro u₀ v₀
        -- Rewrite `L`'s transport statement onto the common subtype domains.
        exact
          (isSaddlePoint_iff_restrict_saddleDom
            (K := L) (hbdry := hLbdry) (u₀ := u₀) (v₀ := v₀)).trans
            (restrictedSaddlePointExists_iff_of_domain_eq
              (M := L) (S := saddleDom1 L) (S' := saddleDom1 K)
              (T := saddleDom2 L) (T' := saddleDom2 K)
              (hS := hDom1.symm) (hT := hDom2.symm) (u₀ := u₀) (v₀ := v₀))
    have hRestrictedSaddle :
        ∀ (u₀ : {u // u ∈ saddleDom1 K}) (v₀ : {v // v ∈ saddleDom2 K}),
          IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => K u v) u₀ v₀ ↔
            IsSaddlePoint (C := {u // u ∈ saddleDom1 K}) (D := {v // v ∈ saddleDom2 K})
              (fun u v => L u v) u₀ v₀ :=
      restrictedSaddlePoint_iff_of_kernel_eq
        (K := K) (L := L) hRestrictedEq
    constructor
    · intro x
      -- Transport the minimax-value predicate through the common restricted kernel.
      exact (hMinimaxK x).trans <| (hRestrictedMinimax x).trans (hMinimaxL x).symm
    · intro u₀ v₀
      constructor
      · intro hsK
        rcases (hSaddleK u₀ v₀).mp hsK with ⟨hu₀, hv₀, hsRestricted⟩
        -- Move the restricted saddle-point witness across the common restricted kernel.
        refine (hSaddleL u₀ v₀).mpr ⟨hu₀, hv₀, ?_⟩
        exact (hRestrictedSaddle ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩).mp hsRestricted
      · intro hsL
        rcases (hSaddleL u₀ v₀).mp hsL with ⟨hu₀, hv₀, hsRestricted⟩
        -- The same witness transports back because the restricted kernels are equal.
        refine (hSaddleK u₀ v₀).mpr ⟨hu₀, hv₀, ?_⟩
        exact (hRestrictedSaddle ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩).mpr hsRestricted

end
