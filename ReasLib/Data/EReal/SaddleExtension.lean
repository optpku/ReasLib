/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.SaddlePoint

/-!
# Signed-infinity extensions of saddle payoffs

A real payoff on `C × D` extends to the ambient product by assigning positive
infinity on `C × Dᶜ`, negative infinity on `Cᶜ × D`, and an arbitrary fallback
where both coordinates lie outside the domain.

For nonempty subsets of finite-dimensional real coordinate spaces, the extension
preserves the row infima on `C` and the column suprema on `D`. It preserves
the maximin and minimax values, and its saddle points are exactly the saddle
points of the restricted payoff viewed in the ambient product.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 36.
-/

@[expose] public section

open Classical in
/-- The signed-infinity extension of a real payoff on `C × D`. It agrees with the payoff on
`C × D`, equals `⊤` on `C × Dᶜ` and `⊥` on `Cᶜ × D`, and uses `Z u v` on `Cᶜ × Dᶜ`. -/
noncomputable def saddleExtensionWith
    {U V : Type*} (C : Set U) (D : Set V) (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : U → V → EReal) : U → V → EReal :=
  fun u v =>
    if hu : u ∈ C then
      if hv : v ∈ D then (K ⟨u, hu⟩ ⟨v, hv⟩ : EReal) else ⊤
    else
      if v ∈ D then ⊥ else Z u v

/-- The signed-infinity extension of a real payoff on `C × D` with constant fallback `z`
(defaulting to zero). It agrees with the payoff on `C × D`, equals `⊤` on `C × Dᶜ` and `⊥` on
`Cᶜ × D`, and equals `z` on `Cᶜ × Dᶜ`. -/
noncomputable def saddleExtension
    {U V : Type*} (C : Set U) (D : Set V) (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (z : EReal := 0) : U → V → EReal :=
  saddleExtensionWith C D K (fun _ _ => z)

-- Proof sketch: Split into cases `u ∈ C`/`u ∉ C` and `v ∈ D`/`v ∉ D`. For the inf/sup
-- identities, show that the `+∞` and `-∞` branches do not affect the relevant extremum,
-- using nonemptiness of `C` and `D` to force the `-∞` (resp. `+∞`) value when outside.
-- Then identify the maximin/minimax expressions over ambient spaces with those over
-- the subtypes `C` and `D`, and transport saddle-value/saddle-point assertions via the
-- already-defined `IsMinimaxValue` and `IsSaddlePoint`.
/-- When `u ∈ C`, the ambient row infimum of the
`±∞`-extension agrees with the subtype row infimum over `D`. -/
lemma saddleExtensionWith_rowInf_eq_of_mem
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (hu : u ∈ C) :
    (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal) :=
  by
    classical
    -- On-domain rows only differ from the subtype family by extra `⊤` values off `D`.
    refine le_antisymm ?_ ?_
    · refine le_iInf ?_
      intro v
      simpa [saddleExtensionWith, hu, v.property] using
        (iInf_le
          (fun w : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u w) v.1)
    · refine le_iInf ?_
      intro v
      by_cases hv : v ∈ D
      · calc
          (iInf fun w : {v // v ∈ D} => (K ⟨u, hu⟩ w : EReal)) ≤
              (K ⟨u, hu⟩ ⟨v, hv⟩ : EReal) :=
            iInf_le (fun w : {v // v ∈ D} => (K ⟨u, hu⟩ w : EReal)) ⟨v, hv⟩
          _ = saddleExtensionWith (C := C) (D := D) K (Z := Z) u v := by
            simp [saddleExtensionWith, hu, hv]
      · have htop :
            (iInf fun w : {v // v ∈ D} => (K ⟨u, hu⟩ w : EReal)) ≤ (⊤ : EReal) :=
          le_top
        simpa [saddleExtensionWith, hu, hv] using htop

/-- For nonempty `D` and `u ∉ C`, the ambient row infimum of the signed-infinity
extension at `u` is `⊥`. -/
lemma saddleExtensionWith_rowInf_eq_bot_of_not_mem
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hD : D.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (hu : u ∉ C) :
    (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      (⊥ : EReal) :=
  by
    rcases hD with ⟨vD, hvD⟩
    -- A single in-domain column already has value `⊥`, so the whole infimum is `⊥`.
    refine le_antisymm ?_ bot_le
    calc
      (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) ≤
          saddleExtensionWith (C := C) (D := D) K (Z := Z) u vD :=
        iInf_le
          (fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) vD
      _ = ⊥ := by
        simp [saddleExtensionWith, hu, hvD]

open Classical in
/-- For nonempty `D`, the extended row infimum equals the infimum over `D` when
`u ∈ C` and equals `⊥` otherwise. In either case the infimum is strictly below `⊤`. -/
private lemma saddleExtensionWith_rowInf_spec
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hD : D.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) :
    (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
        (if hu : u ∈ C then
            iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)
          else ⊥) ∧
      (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) <
          (⊤ : EReal) ∧
      (u ∉ C →
        (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          ⊥) :=
  by
    by_cases hu : u ∈ C
    · have hEq :
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal) :=
        saddleExtensionWith_rowInf_eq_of_mem
          (C := C) (D := D) (K := K) (Z := Z) (u := u) hu
      rcases hD with ⟨vD, hvD⟩
      have hLt :
          (iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)) < (⊤ : EReal) :=
        by
          -- A finite witness from `D` keeps the subtype infimum strictly below `⊤`.
          calc
            (iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)) ≤
                (K ⟨u, hu⟩ ⟨vD, hvD⟩ : EReal) :=
              iInf_le (fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)) ⟨vD, hvD⟩
            _ < ⊤ := by simp
      refine ⟨?_, ?_, ?_⟩
      · simpa [hu] using hEq
      · calc
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal) := hEq
          _ < ⊤ := hLt
      · intro huNot
        contradiction
    · have hEq :
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            (⊥ : EReal) :=
        saddleExtensionWith_rowInf_eq_bot_of_not_mem
          (C := C) (D := D) (hD := hD) (K := K) (Z := Z) (u := u) hu
      refine ⟨?_, ?_, ?_⟩
      · simpa [hu] using hEq
      · simpa [hEq]
      · intro _
        exact hEq

/-- When `v ∈ D`, the ambient column supremum of the
`±∞`-extension agrees with the subtype column supremum over `C`. -/
lemma saddleExtensionWith_colSup_eq_of_mem
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (v : Fin n → ℝ) (hv : v ∈ D) :
    (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) :=
  by
    classical
    -- On-domain columns only differ from the subtype family by extra `⊥` values off `C`.
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      intro u
      by_cases hu : u ∈ C
      · calc
          saddleExtensionWith (C := C) (D := D) K (Z := Z) u v = (K ⟨u, hu⟩ ⟨v, hv⟩ : EReal) := by
            simp [saddleExtensionWith, hu, hv]
          _ ≤ iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) :=
            le_iSup (fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)) ⟨u, hu⟩
      · have hbot : (⊥ : EReal) ≤ iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) :=
          bot_le
        simpa [saddleExtensionWith, hu, hv] using hbot
    · refine iSup_le ?_
      intro u
      calc
        (K u ⟨v, hv⟩ : EReal) = saddleExtensionWith (C := C) (D := D) K (Z := Z) u.1 v := by
          simp [saddleExtensionWith, u.2, hv]
        _ ≤ iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v :=
          le_iSup (fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) u.1

/-- For nonempty `C` and `v ∉ D`, the ambient column supremum of the signed-infinity
extension at `v` is `⊤`. -/
lemma saddleExtensionWith_colSup_eq_top_of_not_mem
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hC : C.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (v : Fin n → ℝ) (hv : v ∉ D) :
    (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      (⊤ : EReal) :=
  by
    rcases hC with ⟨uC, huC⟩
    -- A single in-domain row already has value `⊤`, so the whole supremum is `⊤`.
    refine le_antisymm le_top ?_
    calc
      (⊤ : EReal) = saddleExtensionWith (C := C) (D := D) K (Z := Z) uC v := by
        simp [saddleExtensionWith, huC, hv]
      _ ≤ iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v :=
        le_iSup (fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) uC

open Classical in
/-- For nonempty `C`, the extended column supremum equals the supremum over `C` when
`v ∈ D` and equals `⊤` otherwise. In either case the supremum is strictly above `⊥`. -/
private lemma saddleExtensionWith_colSup_spec
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hC : C.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (v : Fin n → ℝ) :
    (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
        (if hv : v ∈ D then
            iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)
          else ⊤) ∧
      (⊥ : EReal) <
          (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) ∧
      (v ∉ D →
        (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          ⊤) :=
  by
    by_cases hv : v ∈ D
    · have hEq :
          (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) :=
        saddleExtensionWith_colSup_eq_of_mem
          (C := C) (D := D) (K := K) (Z := Z) (v := v) hv
      rcases hC with ⟨uC, huC⟩
      have hLt :
          (⊥ : EReal) < iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) :=
        by
          -- A finite witness from `C` keeps the subtype supremum strictly above `⊥`.
          exact lt_of_lt_of_le (by simp)
            (le_iSup (fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)) ⟨uC, huC⟩)
      refine ⟨?_, ?_, ?_⟩
      · simpa [hv] using hEq
      · calc
          (⊥ : EReal) < iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal) := hLt
          _ = (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) := by
            simpa using hEq.symm
      · intro hvNot
        contradiction
    · have hEq :
          (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            (⊤ : EReal) :=
        saddleExtensionWith_colSup_eq_top_of_not_mem
          (C := C) (D := D) (hC := hC) (K := K) (Z := Z) (v := v) hv
      refine ⟨?_, ?_, ?_⟩
      · simpa [hv] using hEq
      · simpa [hEq]
      · intro _
        exact hEq

/-- For nonempty `D`, the maximin of the signed-infinity extension equals the maximin
of the real payoff coerced to `EReal` on `C × D`. -/
lemma saddleExtensionWith_maximin_eq
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hD : D.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (iSup fun u : Fin m → ℝ =>
        iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      (iSup fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal)) :=
  by
    classical
    -- Outside `C`, the row-infimum is `⊥`, so only the on-domain rows contribute.
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      intro u
      by_cases hu : u ∈ C
      · calc
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              (iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)) :=
            saddleExtensionWith_rowInf_eq_of_mem
              (C := C) (D := D) (K := K) (Z := Z) (u := u) hu
          _ ≤ iSup fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal) :=
            le_iSup (fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal))
              ⟨u, hu⟩
      · calc
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              (⊥ : EReal) :=
            saddleExtensionWith_rowInf_eq_bot_of_not_mem
              (C := C) (D := D) (hD := hD) (K := K) (Z := Z) (u := u) hu
          _ ≤ iSup fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal) :=
            bot_le
    · refine iSup_le ?_
      intro u
      calc
        (iInf fun v : {v // v ∈ D} => (K u v : EReal)) =
            (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u.1 v) := by
          simpa using
            (saddleExtensionWith_rowInf_eq_of_mem
              (C := C) (D := D) (K := K) (Z := Z) (u := u.1) u.2).symm
        _ ≤ iSup fun u : Fin m → ℝ =>
              iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v :=
          le_iSup
            (fun u : Fin m → ℝ =>
              iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v)
            u.1

/-- For nonempty `C`, the minimax of the signed-infinity extension equals the minimax
of the real payoff coerced to `EReal` on `C × D`. -/
lemma saddleExtensionWith_minimax_eq
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hC : C.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (iInf fun v : Fin n → ℝ =>
        iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
      (iInf fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal)) :=
  by
    classical
    -- Outside `D`, the column-supremum is `⊤`, so only the on-domain columns contribute.
    refine le_antisymm ?_ ?_
    · refine le_iInf ?_
      intro v
      calc
        (iInf fun v : Fin n → ℝ =>
            iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) ≤
            (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v.1) :=
          iInf_le
            (fun v : Fin n → ℝ =>
              iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v)
            v.1
        _ = iSup fun u : {u // u ∈ C} => (K u v : EReal) := by
          simpa using
            saddleExtensionWith_colSup_eq_of_mem
              (C := C) (D := D) (K := K) (Z := Z) (v := v.1) v.2
    · refine le_iInf ?_
      intro v
      by_cases hv : v ∈ D
      · calc
          (iInf fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal)) ≤
              (iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)) :=
            iInf_le (fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal))
              ⟨v, hv⟩
          _ = (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) := by
            simpa using
              (saddleExtensionWith_colSup_eq_of_mem
                (C := C) (D := D) (K := K) (Z := Z) (v := v) hv).symm
      · calc
          (iInf fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal)) ≤
              (⊤ : EReal) :=
            le_top
          _ = (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) := by
            simpa using
              (saddleExtensionWith_colSup_eq_top_of_not_mem
                (C := C) (D := D) (hC := hC) (K := K) (Z := Z) (v := v) hv).symm

/-- For nonempty `C` and `D`, the saddle points of the signed-infinity extension
are exactly the ambient pairs in `C × D` that are saddle points of the restricted payoff. -/
lemma saddleExtensionWith_isSaddlePoint_iff
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) (hC : C.Nonempty) (hD : D.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ)
    (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) :
    IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
        (saddleExtensionWith (C := C) (D := D) K (Z := Z)) u₀ v₀ ↔
      ∃ (hu₀ : u₀ ∈ C) (hv₀ : v₀ ∈ D),
        IsSaddlePoint (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal))
          ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ :=
  by
    classical
    constructor
    · intro hs
      rcases hC with ⟨uC, huC⟩
      rcases hD with ⟨vD, hvD⟩
      rcases hs with ⟨hleft, hright⟩
      have hu₀ : u₀ ∈ C := by
        by_contra hu₀
        -- If `u₀ ∉ C`, evaluating the right saddle inequality at `vD ∈ D` forces the center to be `⊥`.
        have hCenterBot :
            saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ v₀ = (⊥ : EReal) :=
          by
            have hle :
                saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ v₀ ≤
                  saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ vD :=
              hright vD
            have hbot :
                saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ vD = (⊥ : EReal) := by
              simp [saddleExtensionWith, hu₀, hvD]
            exact le_bot_iff.mp (hbot ▸ hle)
        by_cases hv₀ : v₀ ∈ D
        · have hleft' := hleft uC
          rw [hCenterBot] at hleft'
          simp [saddleExtensionWith, huC, hv₀] at hleft'
        · have hleft' := hleft uC
          rw [hCenterBot] at hleft'
          simp [saddleExtensionWith, huC, hv₀] at hleft'
      have hv₀ : v₀ ∈ D := by
        by_contra hv₀
        -- If `v₀ ∉ D`, evaluating the left saddle inequality at `uC ∈ C` forces the center to be `⊤`.
        have hCenterTop :
            saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ v₀ = (⊤ : EReal) :=
          by
            have hge :
                saddleExtensionWith (C := C) (D := D) K (Z := Z) uC v₀ ≤
                  saddleExtensionWith (C := C) (D := D) K (Z := Z) u₀ v₀ :=
              hleft uC
            have htop :
                saddleExtensionWith (C := C) (D := D) K (Z := Z) uC v₀ = (⊤ : EReal) := by
              simp [saddleExtensionWith, huC, hv₀]
            exact top_le_iff.mp (htop ▸ hge)
        have hright' := hright vD
        rw [hCenterTop] at hright'
        simp [saddleExtensionWith, hu₀, hvD] at hright'
      refine ⟨hu₀, hv₀, ?_⟩
      refine ⟨?_, ?_⟩
      · intro u
        -- Once the center is known to lie in `C × D`, the left saddle inequality restricts verbatim.
        have hleft' := hleft u.1
        simpa [saddleExtensionWith, hu₀, hv₀, u.2] using hleft'
      · intro v
        -- The right saddle inequality restricts in the same way.
        have hright' := hright v.1
        simpa [saddleExtensionWith, hu₀, hv₀, v.2] using hright'
    · rintro ⟨hu₀, hv₀, hs⟩
      rcases hs with ⟨hleft, hright⟩
      refine ⟨?_, ?_⟩
      · intro u
        by_cases hu : u ∈ C
        · -- On-domain rows reduce to the subtype saddle inequality.
          have hleft' := hleft ⟨u, hu⟩
          simpa [saddleExtensionWith, hu, hu₀, hv₀] using hleft'
        · -- Off-domain rows contribute `⊥`, so the left inequality is automatic.
          simp [saddleExtensionWith, hu, hu₀, hv₀]
      · intro v
        by_cases hv : v ∈ D
        · -- On-domain columns reduce to the subtype saddle inequality.
          have hright' := hright ⟨v, hv⟩
          simpa [saddleExtensionWith, hu₀, hv, hv₀] using hright'
        · -- Off-domain columns contribute `⊤`, so the right inequality is automatic.
          simp [saddleExtensionWith, hu₀, hv₀, hv]

open Classical in
/-- For nonempty `C` and `D`, the signed-infinity extension of a real payoff has row
infima strictly below `⊤` and column suprema strictly above `⊥`. Its row infima agree with
the infima over `D` on `C` and are `⊥` off `C`. Its column suprema agree with the suprema
over `C` on `D` and are `⊤` off `D`. The extension preserves the maximin and minimax
values, the common saddle value, and the saddle points on `C × D`. -/
theorem saddleExtensionWith_inf_sup_and_saddle
    {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (hC : C.Nonempty) (hD : D.Nonempty)
    (K : {u // u ∈ C} → {v // v ∈ D} → ℝ) (Z : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (∀ u : Fin m → ℝ,
        (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            (if hu : u ∈ C then
                iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)
              else ⊥) ∧
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) <
              (⊤ : EReal) ∧
          (u ∉ C →
            (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              ⊥)) ∧
      (∀ v : Fin n → ℝ,
        (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
            (if hv : v ∈ D then
                iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)
              else ⊤) ∧
          (⊥ : EReal) <
              (iSup fun u : Fin m → ℝ =>
                saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) ∧
          (v ∉ D →
            (iSup fun u : Fin m → ℝ =>
                saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              ⊤)) ∧
      (iSup fun u : Fin m → ℝ =>
          iInf fun v : Fin n → ℝ =>
            saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          (iSup fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal)) ∧
      (iInf fun v : Fin n → ℝ =>
          iSup fun u : Fin m → ℝ =>
            saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          (iInf fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal)) ∧
      (∀ x : EReal,
        IsMinimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
              (saddleExtensionWith (C := C) (D := D) K (Z := Z)) x ↔
          IsMinimaxValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) x) ∧
      (∀ (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ),
        IsSaddlePoint (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
              (saddleExtensionWith (C := C) (D := D) K (Z := Z)) u₀ v₀ ↔
          ∃ (hu₀ : u₀ ∈ C) (hv₀ : v₀ ∈ D),
            IsSaddlePoint (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal))
              ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩) :=
  by
    -- Assemble the row/column packages first, then rewrite the outer maximin/minimax expressions.
    have hRow :
        ∀ u : Fin m → ℝ,
          (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              (if hu : u ∈ C then
                  iInf fun v : {v // v ∈ D} => (K ⟨u, hu⟩ v : EReal)
                else ⊥) ∧
            (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) <
                (⊤ : EReal) ∧
            (u ∉ C →
              (iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
                ⊥) :=
      fun u => saddleExtensionWith_rowInf_spec
        (C := C) (D := D) (hD := hD) (K := K) (Z := Z) u
    have hCol :
        ∀ v : Fin n → ℝ,
          (iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
              (if hv : v ∈ D then
                  iSup fun u : {u // u ∈ C} => (K u ⟨v, hv⟩ : EReal)
                else ⊤) ∧
            (⊥ : EReal) <
                (iSup fun u : Fin m → ℝ =>
                  saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) ∧
            (v ∉ D →
              (iSup fun u : Fin m → ℝ =>
                  saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
                ⊤) :=
      fun v => saddleExtensionWith_colSup_spec
        (C := C) (D := D) (hC := hC) (K := K) (Z := Z) v
    have hMax :
        (iSup fun u : Fin m → ℝ =>
            iInf fun v : Fin n → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          (iSup fun u : {u // u ∈ C} => iInf fun v : {v // v ∈ D} => (K u v : EReal)) :=
      saddleExtensionWith_maximin_eq
        (C := C) (D := D) (hD := hD) (K := K) (Z := Z)
    have hMin :
        (iInf fun v : Fin n → ℝ =>
            iSup fun u : Fin m → ℝ => saddleExtensionWith (C := C) (D := D) K (Z := Z) u v) =
          (iInf fun v : {v // v ∈ D} => iSup fun u : {u // u ∈ C} => (K u v : EReal)) :=
      saddleExtensionWith_minimax_eq
        (C := C) (D := D) (hC := hC) (K := K) (Z := Z)
    refine ⟨hRow, hCol, hMax, hMin, ?_, ?_⟩
    · intro x
      -- The minimax-value predicate only changes by rewriting maximin/minimax along `hMax` and `hMin`.
      constructor
      · rintro ⟨_, _, hEq, hx⟩
        rcases hC with ⟨uC, huC⟩
        rcases hD with ⟨vD, hvD⟩
        refine ⟨⟨⟨uC, huC⟩⟩, ⟨⟨vD, hvD⟩⟩, ?_, ?_⟩
        · calc
            maximinValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) =
                maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                  (saddleExtensionWith (C := C) (D := D) K (Z := Z)) := by
                  simpa [maximinValue] using hMax.symm
            _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                  (saddleExtensionWith (C := C) (D := D) K (Z := Z)) := hEq
            _ = minimaxValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) := by
                  simpa [minimaxValue] using hMin
        · calc
            x = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                  (saddleExtensionWith (C := C) (D := D) K (Z := Z)) := hx
            _ = maximinValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) := by
                  simpa [maximinValue] using hMax
      · rintro ⟨_, _, hEq, hx⟩
        refine ⟨inferInstance, inferInstance, ?_, ?_⟩
        · calc
            maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                (saddleExtensionWith (C := C) (D := D) K (Z := Z)) =
                maximinValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) := by
                  simpa [maximinValue] using hMax
            _ = minimaxValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) := hEq
            _ = minimaxValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                  (saddleExtensionWith (C := C) (D := D) K (Z := Z)) := by
                  simpa [minimaxValue] using hMin.symm
        · calc
            x = maximinValue (C := {u // u ∈ C}) (D := {v // v ∈ D}) (fun u v => (K u v : EReal)) := hx
            _ = maximinValue (C := (Fin m → ℝ)) (D := (Fin n → ℝ))
                  (saddleExtensionWith (C := C) (D := D) K (Z := Z)) := by
                  simpa [maximinValue] using hMax.symm
    · intro u₀ v₀
      -- Saddle points transport exactly once the center is known to lie in `C × D`.
      exact saddleExtensionWith_isSaddlePoint_iff
        (C := C) (D := D) (hC := hC) (hD := hD) (K := K) (Z := Z) u₀ v₀

end
