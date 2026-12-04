module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
public import ReasLib.Analysis.Convex.Bifunction.RelativeContinuity
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.Topology
public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional limits of saddle bifunctions

For an extended-real bifunction that is globally concave in its first variable and
convex in its second, `Bifunction.exists_split_directionalKernel` gives a finite
right directional limit at each point of an open convex product where the
bifunction is finite. The resulting function of the two directions is positively
homogeneous, concave in the first direction, and convex in the second.

The mixed limit equals the sum of the limits obtained by varying one coordinate
at a time. The estimates bound moving-coordinate secant quotients using the
corresponding axis limits, and positive rescaling extends the result from
directions that stay in the product for steps up to one to arbitrary directions.
-/

public section

namespace Bifunction

open Filter Set

private lemma finiteQuotient_eq_coe {a b : EReal} (t : ℝ)
    (ha : a ≠ ⊤ ∧ a ≠ ⊥) (hb : b ≠ ⊤ ∧ b ≠ ⊥) :
    (a - b) / (t : EReal) = (((a.toReal - b.toReal) / t : ℝ) : EReal) := by
  conv_lhs =>
    rw [← EReal.coe_toReal ha.1 ha.2, ← EReal.coe_toReal hb.1 hb.2]
  rw [EReal.div_eq_inv_mul, ← EReal.coe_sub, ← EReal.coe_inv, ← EReal.coe_mul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

private lemma finiteQuotient_toReal {a b : EReal} (t : ℝ)
    (ha : a ≠ ⊤ ∧ a ≠ ⊥) (hb : b ≠ ⊤ ∧ b ≠ ⊥) :
    ((a - b) / (t : EReal)).toReal = (a.toReal - b.toReal) / t := by
  rw [finiteQuotient_eq_coe t ha hb, EReal.toReal_coe]

private lemma secantQuotient_finite {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x u : Fin m → ℝ} {t : ℝ}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) (hstep : f (x + t • u) ≠ ⊤ ∧ f (x + t • u) ≠ ⊥)
    (_ht : 0 < t) :
    directionalDifferenceQuotientAt f x u t ≠ ⊤ ∧
      directionalDifferenceQuotientAt f x u t ≠ ⊥ := by
  rw [directionalDifferenceQuotientAt, finiteQuotient_eq_coe t hstep hx]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private lemma tendsto_fixedSecondIncrement
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτle : ∀ i, τ i ≤ 1)
    (hτtendsto : Filter.Tendsto τ Filter.atTop (nhds (0 : ℝ)))
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1)
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ))) :
    Filter.Tendsto
      (fun i =>
        (((K (u + τ i • u') (v + η • v') - K (u + τ i • u') v) / (η : EReal)).toReal : ℝ))
      Filter.atTop
      (nhds (((K u (v + η • v') - K u v) / (η : EReal)).toReal : ℝ)) := by
  have hyStep : v + η • v' ∈ D := hD_conv.add_smul_mem hv hv' ⟨hηpos.le, hηle⟩
  have hxStep (i : ℕ) : u + τ i • u' ∈ C :=
    hC_conv.add_smul_mem hu hu' ⟨(hτpos i).le, hτle i⟩
  have hRay : Filter.Tendsto (fun i => u + τ i • u') Filter.atTop (nhds u) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := u)).add (hτtendsto.smul (tendsto_const_nhds (x := u')))
  have hSlice z (hz : z ∈ D) : ContinuousAt (fun w => (K w z).toReal) u := by
    have hConv := convexOn_toReal_on_affine_of_finite (hK.1 z) hC_conv
      (fun w hw => by
        have h := hFinite w hw z hz
        exact ⟨fun hbot => h.1 (EReal.neg_eq_bot_iff.mp hbot),
          fun htop => h.2 (EReal.neg_eq_top_iff.mp htop)⟩)
    have hCont := (hConv.continuousOn hC_open u hu).continuousAt (hC_open.mem_nhds hu)
    have hNeg : ContinuousAt (fun w => -(-K w z).toReal) u := hCont.neg
    simpa only [EReal.toReal_neg_eq, neg_neg] using hNeg
  have hDiff := (((hSlice _ hyStep).tendsto.comp hRay).sub
    ((hSlice _ hv).tendsto.comp hRay)).div_const η
  rw [finiteQuotient_toReal η (hFinite _ hu _ hyStep) (hFinite _ hu _ hv)]
  refine hDiff.congr' (Filter.Eventually.of_forall fun i => ?_)
  exact (finiteQuotient_toReal η (hFinite _ (hxStep i) _ hyStep)
    (hFinite _ (hxStep i) _ hv)).symm

private lemma tendsto_fixedFirstIncrement
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτle : ∀ i, τ i ≤ 1)
    (hτtendsto : Filter.Tendsto τ Filter.atTop (nhds (0 : ℝ)))
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ)))
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1)
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ))) :
    Filter.Tendsto
      (fun i =>
        (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ))
      Filter.atTop
      (nhds (((K (u + η • u') v - K u v) / (η : EReal)).toReal : ℝ)) := by
  have hyStep : u + η • u' ∈ C := hC_conv.add_smul_mem hu hu' ⟨hηpos.le, hηle⟩
  have hxStep (i : ℕ) : v + τ i • v' ∈ D :=
    hD_conv.add_smul_mem hv hv' ⟨(hτpos i).le, hτle i⟩
  have hRay : Filter.Tendsto (fun i => v + τ i • v') Filter.atTop (nhds v) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := v)).add (hτtendsto.smul (tendsto_const_nhds (x := v')))
  have hSlice z (hz : z ∈ C) : ContinuousAt (fun w => (K z w).toReal) v := by
    have hConv := convexOn_toReal_on_affine_of_finite (hK.2 z) hD_conv
      (fun w hw => ⟨(hFinite z hz w hw).2, (hFinite z hz w hw).1⟩)
    exact (hConv.continuousOn hD_open v hv).continuousAt (hD_open.mem_nhds hv)
  have hDiff := (((hSlice _ hyStep).tendsto.comp hRay).sub
    ((hSlice _ hu).tendsto.comp hRay)).div_const η
  rw [finiteQuotient_toReal η (hFinite _ hyStep _ hv) (hFinite _ hu _ hv)]
  refine hDiff.congr' (Filter.Eventually.of_forall fun i => ?_)
  exact (finiteQuotient_toReal η (hFinite _ hyStep _ (hxStep i))
    (hFinite _ hu _ (hxStep i))).symm

/-- For a globally concave-convex extended-real kernel finite on an open convex product,
the second-variable increment at the moving first coordinate is eventually at most the second-axis
directional limit plus `ε`, along positive null steps bounded by one. -/
lemma eventually_movingSecondIncrement_le_axis_add
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (_hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (hAxisSecond :
      ∀ v'', HasDirectionalLimit K u v 0 v'' (Kdir 0 v'' : EReal))
    {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτle : ∀ i, τ i ≤ 1)
    (hτtendsto : Filter.Tendsto τ Filter.atTop (nhds (0 : ℝ)))
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in Filter.atTop,
      (((K (u + τ i • u') (v + τ i • v') - K (u + τ i • u') v) / (τ i : EReal)).toReal : ℝ) ≤
        Kdir 0 v' + ε := by
  let σ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hσWithin :
      Filter.Tendsto σ Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Filter.Eventually.of_forall fun k => by
      dsimp [σ]
      simpa [Set.mem_Ioi] using (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  have hAxisSecondReal :
      Filter.Tendsto
        (fun k => (((K u (v + σ k • v') - K u v) / (σ k : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (Kdir 0 v')) := by
    have hAxisSecondE :
        Filter.Tendsto
          (fun k => directionalDifferenceQuotient K u v 0 v' (σ k))
          Filter.atTop
          (nhds ((Kdir 0 v' : ℝ) : EReal)) :=
      (hAxisSecond v').2.2.comp hσWithin
    have hAxisSecondToReal :
        Filter.Tendsto
          (fun k => (directionalDifferenceQuotient K u v 0 v' (σ k)).toReal)
          Filter.atTop
          (nhds (Kdir 0 v')) := by
      simpa only [Function.comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal
          (a := ((Kdir 0 v' : ℝ) : EReal)) (by simp) (by simp)).comp hAxisSecondE
    simpa [directionalDifferenceQuotient] using hAxisSecondToReal
  have hAxisUpper :
      ∀ᶠ k in Filter.atTop,
        (((K u (v + σ k • v') - K u v) / (σ k : EReal)).toReal : ℝ) <
          Kdir 0 v' + ε / 2 :=
    hAxisSecondReal (Iio_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.1 hAxisUpper with ⟨N, hN⟩
  let η : ℝ := σ N
  have hηpos : 0 < η := by
    dsimp [η, σ]
    positivity
  have hηle : η ≤ 1 := by
    dsimp [η, σ]
    refine (one_div_le (show 0 < ((N : ℝ) + 1) by positivity) (show 0 < (1 : ℝ) by positivity)).2 ?_
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by
      exact le_add_of_nonneg_left (show (0 : ℝ) ≤ N by positivity)
    simp [this]
  have hBaseEta :
      (((K u (v + η • v') - K u v) / (η : EReal)).toReal : ℝ) < Kdir 0 v' + ε / 2 := by
    have := hN N le_rfl
    simpa [η, σ] using this
  have hMovedEta :
      Filter.Tendsto
        (fun i =>
          (((K (u + τ i • u') (v + η • v') - K (u + τ i • u') v) / (η : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (((K u (v + η • v') - K u v) / (η : EReal)).toReal : ℝ)) :=
    tendsto_fixedSecondIncrement
      (C := C) (D := D) (K := K)
      hC_open hC_conv hD_conv hK hFinite hu hv
      hτpos hτle hτtendsto hu' hηpos hηle hv'
  have hMovedEtaUpper :
      ∀ᶠ i in Filter.atTop,
        (((K (u + τ i • u') (v + η • v') - K (u + τ i • u') v) / (η : EReal)).toReal : ℝ) <
          (((K u (v + η • v') - K u v) / (η : EReal)).toReal : ℝ) + ε / 2 :=
    hMovedEta (Iio_mem_nhds (by linarith))
  have hTauLtEta : ∀ᶠ i in Filter.atTop, τ i < η := by
    have hNhds : Set.Iio η ∈ nhds (0 : ℝ) := Iio_mem_nhds hηpos
    exact hτtendsto hNhds
  filter_upwards [hMovedEtaUpper, hTauLtEta] with i hiMoved hiTau
  have huu' : u + u' ∈ C := hu'
  -- Convexity keeps the translated first-variable point in `C`.
  have huStep : u + τ i • u' ∈ C :=
    hC_conv.add_smul_mem hu huu' ⟨(hτpos i).le, hτle i⟩
  let g : (Fin n → ℝ) → EReal := fun z => K (u + τ i • u') z
  have hg : ConvexFunction g := by
    -- Fixing the translated first argument preserves convexity in the second variable.
    simpa [g] using hK.2 (u + τ i • u')
  have hgv : g v ≠ (⊤ : EReal) ∧ g v ≠ (⊥ : EReal) := by
    -- The base point of the translated second slice is still finite.
    simpa [g] using hFinite (u + τ i • u') huStep v hv
  have hmono : MonotoneOn (directionalDifferenceQuotientAt g v v') (Set.Ioi (0 : ℝ)) :=
    directionalDifferenceQuotientAt_monotoneOn g hg v v' hgv
  have hquot_le :
      directionalDifferenceQuotientAt g v v' (τ i) ≤
        directionalDifferenceQuotientAt g v v' η :=
    hmono (by simpa using hτpos i) (by simpa using hηpos) hiTau.le
  have hvv' : v + v' ∈ D := hv'
  -- Convexity keeps the diagonal second-variable point in `D`.
  have hvDiag : v + τ i • v' ∈ D :=
    hD_conv.add_smul_mem hv hvv' ⟨(hτpos i).le, hτle i⟩
  -- The fixed step `η` stays on the same segment in `D`.
  have hvEta : v + η • v' ∈ D :=
    hD_conv.add_smul_mem hv hvv' ⟨hηpos.le, hηle⟩
  have hDiagFinite :
      directionalDifferenceQuotientAt g v v' (τ i) ≠ (⊤ : EReal) ∧
        directionalDifferenceQuotientAt g v v' (τ i) ≠ (⊥ : EReal) :=
    secantQuotient_finite
      (f := g) (x := v) (u := v') (t := τ i) hgv
      (by simpa [g] using hFinite (u + τ i • u') huStep (v + τ i • v') hvDiag)
      (hτpos i)
  have hEtaFinite :
      directionalDifferenceQuotientAt g v v' η ≠ (⊤ : EReal) ∧
        directionalDifferenceQuotientAt g v v' η ≠ (⊥ : EReal) :=
    secantQuotient_finite
      (f := g) (x := v) (u := v') (t := η) hgv
      (by simpa [g] using hFinite (u + τ i • u') huStep (v + η • v') hvEta)
      hηpos
  have hquot_le_real :
      (((K (u + τ i • u') (v + τ i • v') - K (u + τ i • u') v) / (τ i : EReal)).toReal : ℝ) ≤
        (((K (u + τ i • u') (v + η • v') - K (u + τ i • u') v) / (η : EReal)).toReal : ℝ) := by
    exact
      EReal.toReal_le_toReal
        (by simpa [g, directionalDifferenceQuotientAt] using hquot_le)
        hDiagFinite.2 hEtaFinite.1
  have hMovedBase :
      (((K (u + τ i • u') (v + η • v') - K (u + τ i • u') v) / (η : EReal)).toReal : ℝ) <
        Kdir 0 v' + ε := by
    linarith
  linarith

/-- For a globally concave-convex extended-real kernel finite on an open convex product,
the first-variable increment at the moving second coordinate is eventually at least the first-axis
directional limit minus `ε`, along positive null steps bounded by one. -/
lemma eventually_axis_sub_le_movingFirstIncrement
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (_hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (hAxisFirst :
      ∀ u'', HasDirectionalLimit K u v u'' 0 (Kdir u'' 0 : EReal))
    {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτle : ∀ i, τ i ≤ 1)
    (hτtendsto : Filter.Tendsto τ Filter.atTop (nhds (0 : ℝ)))
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ)))
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in Filter.atTop,
      Kdir u' 0 - ε ≤
        (((K (u + τ i • u') (v + τ i • v') - K u (v + τ i • v')) / (τ i : EReal)).toReal : ℝ) := by
  let σ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hσWithin :
      Filter.Tendsto σ Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Filter.Eventually.of_forall fun k => by
      dsimp [σ]
      simpa [Set.mem_Ioi] using (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  have hAxisFirstReal :
      Filter.Tendsto
        (fun k => (((K (u + σ k • u') v - K u v) / (σ k : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (Kdir u' 0)) := by
    have hAxisFirstE :
        Filter.Tendsto
          (fun k => directionalDifferenceQuotient K u v u' 0 (σ k))
          Filter.atTop
          (nhds ((Kdir u' 0 : ℝ) : EReal)) :=
      (hAxisFirst u').2.2.comp hσWithin
    have hAxisFirstToReal :
        Filter.Tendsto
          (fun k => (directionalDifferenceQuotient K u v u' 0 (σ k)).toReal)
          Filter.atTop
          (nhds (Kdir u' 0)) := by
      simpa only [Function.comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal
          (a := ((Kdir u' 0 : ℝ) : EReal)) (by simp) (by simp)).comp hAxisFirstE
    simpa [directionalDifferenceQuotient] using hAxisFirstToReal
  have hAxisLower :
      ∀ᶠ k in Filter.atTop,
        Kdir u' 0 - ε / 2 <
          (((K (u + σ k • u') v - K u v) / (σ k : EReal)).toReal : ℝ) :=
    hAxisFirstReal (Ioi_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.1 hAxisLower with ⟨N, hN⟩
  let η : ℝ := σ N
  have hηpos : 0 < η := by
    dsimp [η, σ]
    positivity
  have hηle : η ≤ 1 := by
    dsimp [η, σ]
    refine (one_div_le (show 0 < ((N : ℝ) + 1) by positivity) (show 0 < (1 : ℝ) by positivity)).2 ?_
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by
      exact le_add_of_nonneg_left (show (0 : ℝ) ≤ N by positivity)
    simp [this]
  have hBaseEta :
      Kdir u' 0 - ε / 2 <
        (((K (u + η • u') v - K u v) / (η : EReal)).toReal : ℝ) := by
    have := hN N le_rfl
    simpa [η, σ] using this
  have hMovedEta :
      Filter.Tendsto
        (fun i =>
          (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (((K (u + η • u') v - K u v) / (η : EReal)).toReal : ℝ)) :=
    tendsto_fixedFirstIncrement
      (C := C) (D := D) (K := K)
      hD_open hC_conv hD_conv hK hFinite hu hv
      hτpos hτle hτtendsto hv' hηpos hηle hu'
  have hMovedEtaLower :
      ∀ᶠ i in Filter.atTop,
        (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ) >
          (((K (u + η • u') v - K u v) / (η : EReal)).toReal : ℝ) - ε / 2 :=
    hMovedEta (Ioi_mem_nhds (by linarith))
  have hTauLtEta : ∀ᶠ i in Filter.atTop, τ i < η := by
    have hNhds : Set.Iio η ∈ nhds (0 : ℝ) := Iio_mem_nhds hηpos
    exact hτtendsto hNhds
  filter_upwards [hMovedEtaLower, hTauLtEta] with i hiMoved hiTau
  have hvv' : v + v' ∈ D := hv'
  -- Convexity keeps the translated second-variable point in `D`.
  have hvStep : v + τ i • v' ∈ D :=
    hD_conv.add_smul_mem hv hvv' ⟨(hτpos i).le, hτle i⟩
  let f : (Fin m → ℝ) → EReal := fun x => -K x (v + τ i • v')
  have hf : ConvexFunction f := by
    -- Fixing the translated second argument preserves convexity after negation.
    simpa [f] using hK.1 (v + τ i • v')
  have hfu : f u ≠ (⊤ : EReal) ∧ f u ≠ (⊥ : EReal) := by
    have hbase : K u (v + τ i • v') ≠ (⊤ : EReal) ∧ K u (v + τ i • v') ≠ (⊥ : EReal) :=
      hFinite u hu (v + τ i • v') hvStep
    exact ⟨by simpa [f] using hbase.2, by simpa [f] using hbase.1⟩
  have hmono : MonotoneOn (directionalDifferenceQuotientAt f u u') (Set.Ioi (0 : ℝ)) :=
    directionalDifferenceQuotientAt_monotoneOn f hf u u' hfu
  have hquot_le :
      directionalDifferenceQuotientAt f u u' (τ i) ≤
        directionalDifferenceQuotientAt f u u' η :=
    hmono (by simpa using hτpos i) (by simpa using hηpos) hiTau.le
  have huu' : u + u' ∈ C := hu'
  -- Convexity keeps the diagonal first-variable point in `C`.
  have huDiag : u + τ i • u' ∈ C :=
    hC_conv.add_smul_mem hu huu' ⟨(hτpos i).le, hτle i⟩
  -- The fixed step `η` stays on the same segment in `C`.
  have huEta : u + η • u' ∈ C :=
    hC_conv.add_smul_mem hu huu' ⟨hηpos.le, hηle⟩
  have hDiagFinite :
      directionalDifferenceQuotientAt f u u' (τ i) ≠ (⊤ : EReal) ∧
        directionalDifferenceQuotientAt f u u' (τ i) ≠ (⊥ : EReal) :=
    secantQuotient_finite
      (f := f) (x := u) (u := u') (t := τ i) hfu
      (by
        have hbase : K (u + τ i • u') (v + τ i • v') ≠ (⊤ : EReal) ∧
            K (u + τ i • u') (v + τ i • v') ≠ (⊥ : EReal) :=
          hFinite (u + τ i • u') huDiag (v + τ i • v') hvStep
        exact ⟨by simpa [f] using hbase.2, by simpa [f] using hbase.1⟩)
      (hτpos i)
  have hfDiagStep :
      f (u + τ i • u') ≠ (⊤ : EReal) ∧ f (u + τ i • u') ≠ (⊥ : EReal) := by
    have hbase : K (u + τ i • u') (v + τ i • v') ≠ (⊤ : EReal) ∧
        K (u + τ i • u') (v + τ i • v') ≠ (⊥ : EReal) :=
      hFinite (u + τ i • u') huDiag (v + τ i • v') hvStep
    exact ⟨by simpa [f] using hbase.2, by simpa [f] using hbase.1⟩
  have hEtaFinite :
      directionalDifferenceQuotientAt f u u' η ≠ (⊤ : EReal) ∧
        directionalDifferenceQuotientAt f u u' η ≠ (⊥ : EReal) :=
    secantQuotient_finite
      (f := f) (x := u) (u := u') (t := η) hfu
      (by
        have hbase : K (u + η • u') (v + τ i • v') ≠ (⊤ : EReal) ∧
            K (u + η • u') (v + τ i • v') ≠ (⊥ : EReal) :=
          hFinite (u + η • u') huEta (v + τ i • v') hvStep
        exact ⟨by simpa [f] using hbase.2, by simpa [f] using hbase.1⟩)
      hηpos
  have hfEtaStep :
      f (u + η • u') ≠ (⊤ : EReal) ∧ f (u + η • u') ≠ (⊥ : EReal) := by
    have hbase : K (u + η • u') (v + τ i • v') ≠ (⊤ : EReal) ∧
        K (u + η • u') (v + τ i • v') ≠ (⊥ : EReal) :=
      hFinite (u + η • u') huEta (v + τ i • v') hvStep
    exact ⟨by simpa [f] using hbase.2, by simpa [f] using hbase.1⟩
  have hquot_le_real :
      (directionalDifferenceQuotientAt f u u' (τ i)).toReal ≤
        (directionalDifferenceQuotientAt f u u' η).toReal := by
    exact EReal.toReal_le_toReal hquot_le hDiagFinite.2 hEtaFinite.1
  have hdiagRewrite :
      (directionalDifferenceQuotientAt f u u' (τ i)).toReal =
        -(((K (u + τ i • u') (v + τ i • v') - K u (v + τ i • v')) / (τ i : EReal)).toReal : ℝ) := by
    have hleft :
        -directionalDifferenceQuotientAt f u u' (τ i) =
          ((K (u + τ i • u') (v + τ i • v') - K u (v + τ i • v')) / (τ i : EReal)) := by
      rw [directionalDifferenceQuotientAt, EReal.div_eq_inv_mul, neg_mul_eq_mul_neg]
      rw [EReal.neg_sub (Or.inl hfDiagStep.2) (Or.inr hfu.1)]
      rw [← EReal.div_eq_inv_mul]
      simp [f, sub_eq_add_neg]
    have hdiagReal :
        (((K (u + τ i • u') (v + τ i • v') - K u (v + τ i • v')) / (τ i : EReal)).toReal : ℝ) =
          -(directionalDifferenceQuotientAt f u u' (τ i)).toReal := by
      simpa using congrArg EReal.toReal hleft.symm
    linarith
  have hEtaRewrite :
      (directionalDifferenceQuotientAt f u u' η).toReal =
        -(((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ) := by
    have hleft :
        -directionalDifferenceQuotientAt f u u' η =
          ((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)) := by
      rw [directionalDifferenceQuotientAt, EReal.div_eq_inv_mul, neg_mul_eq_mul_neg]
      rw [EReal.neg_sub (Or.inl hfEtaStep.2) (Or.inr hfu.1)]
      rw [← EReal.div_eq_inv_mul]
      simp [f, sub_eq_add_neg]
    have hEtaReal :
        (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ) =
          -(directionalDifferenceQuotientAt f u u' η).toReal := by
      simpa using congrArg EReal.toReal hleft.symm
    linarith
  have hfixed_le_diag :
      (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ) ≤
        (((K (u + τ i • u') (v + τ i • v') - K u (v + τ i • v')) / (τ i : EReal)).toReal : ℝ) := by
    linarith
  have hMovedBase :
      Kdir u' 0 - ε <
        (((K (u + η • u') (v + τ i • v') - K u (v + τ i • v')) / (η : EReal)).toReal : ℝ) := by
    linarith
  linarith

private lemma mixedQuotient_eq_axis_add_moved
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1)
    {u' : Fin m → ℝ} {v' : Fin n → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ))) :
    let mixedQ :=
      (directionalDifferenceQuotient K u v u' v' t).toReal
    let firstAxisQ :=
      (((K (u + t • u') v - K u v) / (t : EReal)).toReal : ℝ)
    let secondAxisQ :=
      (((K u (v + t • v') - K u v) / (t : EReal)).toReal : ℝ)
    let movedFirstQ :=
      (((K (u + t • u') (v + t • v') - K u (v + t • v')) / (t : EReal)).toReal : ℝ)
    let movedSecondQ :=
      (((K (u + t • u') (v + t • v') - K (u + t • u') v) / (t : EReal)).toReal : ℝ)
    mixedQ = firstAxisQ + movedSecondQ ∧ mixedQ = secondAxisQ + movedFirstQ := by
  have huStep : u + t • u' ∈ C := hC_conv.add_smul_mem hu hu' ⟨ht_pos.le, ht_le⟩
  have hvStep : v + t • v' ∈ D := hD_conv.add_smul_mem hv hv' ⟨ht_pos.le, ht_le⟩
  have hMixed := hFinite _ huStep _ hvStep
  have hFirst := hFinite _ huStep _ hv
  have hSecond := hFinite _ hu _ hvStep
  have hBase := hFinite _ hu _ hv
  dsimp [directionalDifferenceQuotient]
  constructor
  · rw [finiteQuotient_toReal t hMixed hBase, finiteQuotient_toReal t hFirst hBase,
      finiteQuotient_toReal t hMixed hFirst, ← add_div]
    ring
  · rw [finiteQuotient_toReal t hMixed hBase, finiteQuotient_toReal t hSecond hBase,
      finiteQuotient_toReal t hMixed hSecond, ← add_div]
    ring

private lemma tendsto_split_along_pos_nullSeq
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (hAxisFirst :
      ∀ u'', HasDirectionalLimit K u v u'' 0 (Kdir u'' 0 : EReal))
    (hAxisSecond :
      ∀ v'', HasDirectionalLimit K u v 0 v'' (Kdir 0 v'' : EReal))
    (hKdir_split : ∀ u'' v'', Kdir u'' v'' = Kdir u'' 0 + Kdir 0 v'')
    {τ : ℕ → ℝ}
    (hτWithin : Filter.Tendsto τ Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))))
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ))) :
    Filter.Tendsto
      (fun i => (directionalDifferenceQuotient K u v u' v' (τ i)).toReal)
      Filter.atTop
      (nhds (Kdir u' v')) := by
  obtain ⟨hτtendsto, hτeventPos⟩ := tendsto_nhdsWithin_iff.mp hτWithin
  have hτeventLe : ∀ᶠ i in Filter.atTop, τ i ≤ 1 := by
    -- Eventually the positive null sequence lies inside the short-step range used by the local helpers.
    have hτeventLt : ∀ᶠ i in Filter.atTop, τ i < 1 :=
      hτtendsto (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact Filter.Eventually.mono hτeventLt fun _ hi => le_of_lt hi
  rcases Filter.eventually_atTop.1 (hτeventPos.and hτeventLe) with ⟨N, hN⟩
  let σ : ℕ → ℝ := fun i => τ (i + N)
  have hσWithin :
      Filter.Tendsto σ Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
    -- Shifting to a tail keeps the same right-limit at `0`.
    exact hτWithin.comp (Filter.tendsto_add_atTop_nat N)
  have hσtendsto : Filter.Tendsto σ Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_nhdsWithin_iff.mp hσWithin).1
  have hσpos : ∀ i, 0 < σ i := by
    intro i
    exact (hN (i + N) (le_add_of_nonneg_left (Nat.zero_le i))).1
  have hσle : ∀ i, σ i ≤ 1 := by
    intro i
    exact (hN (i + N) (le_add_of_nonneg_left (Nat.zero_le i))).2
  have hAxisFirstReal :
      Filter.Tendsto
        (fun i => (((K (u + σ i • u') v - K u v) / (σ i : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (Kdir u' 0)) := by
    have hAxisFirstE :
        Filter.Tendsto
          (fun i => directionalDifferenceQuotient K u v u' 0 (σ i))
          Filter.atTop
          (nhds ((Kdir u' 0 : ℝ) : EReal)) :=
      (hAxisFirst u').2.2.comp hσWithin
    have hAxisFirstToReal :
        Filter.Tendsto
          (fun i => (directionalDifferenceQuotient K u v u' 0 (σ i)).toReal)
          Filter.atTop
          (nhds (Kdir u' 0)) := by
      simpa only [Function.comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal
          (a := ((Kdir u' 0 : ℝ) : EReal)) (by simp) (by simp)).comp hAxisFirstE
    simpa [directionalDifferenceQuotient] using hAxisFirstToReal
  have hAxisSecondReal :
      Filter.Tendsto
        (fun i => (((K u (v + σ i • v') - K u v) / (σ i : EReal)).toReal : ℝ))
        Filter.atTop
        (nhds (Kdir 0 v')) := by
    have hAxisSecondE :
        Filter.Tendsto
          (fun i => directionalDifferenceQuotient K u v 0 v' (σ i))
          Filter.atTop
          (nhds ((Kdir 0 v' : ℝ) : EReal)) :=
      (hAxisSecond v').2.2.comp hσWithin
    have hAxisSecondToReal :
        Filter.Tendsto
          (fun i => (directionalDifferenceQuotient K u v 0 v' (σ i)).toReal)
          Filter.atTop
          (nhds (Kdir 0 v')) := by
      simpa only [Function.comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal
          (a := ((Kdir 0 v' : ℝ) : EReal)) (by simp) (by simp)).comp hAxisSecondE
    simpa [directionalDifferenceQuotient] using hAxisSecondToReal
  have hShifted :
      Filter.Tendsto
        (fun i => (directionalDifferenceQuotient K u v u' v' (σ i)).toReal)
        Filter.atTop
        (nhds (Kdir u' v')) := by
    -- The mixed quotient is squeezed between the split-kernel value plus or minus an arbitrary error.
    rw [tendsto_order]
    constructor
    · intro a ha
      let ε : ℝ := (Kdir u' v' - a) / 2
      have hε : 0 < ε := by
        dsimp [ε]
        linarith
      have hAxisLower :
          ∀ᶠ i in Filter.atTop,
            Kdir 0 v' - ε <
              (((K u (v + σ i • v') - K u v) / (σ i : EReal)).toReal : ℝ) :=
        hAxisSecondReal (Ioi_mem_nhds (by linarith : Kdir 0 v' - ε < Kdir 0 v'))
      have hMovedLower :
          ∀ᶠ i in Filter.atTop,
            Kdir u' 0 - ε ≤
              (((K (u + σ i • u') (v + σ i • v') - K u (v + σ i • v')) /
                  (σ i : EReal)).toReal : ℝ) :=
        eventually_axis_sub_le_movingFirstIncrement
          (C := C) (D := D) (K := K) (Kdir := Kdir)
          hC_open hD_open hC_conv hD_conv hK hFinite hu hv
          hAxisFirst hσpos hσle hσtendsto hv' hu' hε
      filter_upwards [hAxisLower, hMovedLower] with i hiAxis hiMoved
      rcases
          mixedQuotient_eq_axis_add_moved
            (C := C) (D := D) (K := K)
            hC_conv hD_conv hFinite hu hv
            (t := σ i) (hσpos i) (hσle i) hu' hv' with
        ⟨_hFirstSplit, hSecondSplit⟩
      -- Use the decomposition through the moved first increment to get the lower bound.
      have hSplit := hKdir_split u' v'
      have hLower :
          a <
            (((K u (v + σ i • v') - K u v) / (σ i : EReal)).toReal : ℝ) +
              (((K (u + σ i • u') (v + σ i • v') - K u (v + σ i • v')) /
                  (σ i : EReal)).toReal : ℝ) := by
        dsimp [ε] at hiAxis hiMoved ⊢
        linarith
      simpa [hSecondSplit] using hLower
    · intro b hb
      let ε : ℝ := (b - Kdir u' v') / 2
      have hε : 0 < ε := by
        dsimp [ε]
        linarith
      have hAxisUpper :
          ∀ᶠ i in Filter.atTop,
            (((K (u + σ i • u') v - K u v) / (σ i : EReal)).toReal : ℝ) <
              Kdir u' 0 + ε :=
        hAxisFirstReal (Iio_mem_nhds (by linarith : Kdir u' 0 < Kdir u' 0 + ε))
      have hMovedUpper :
          ∀ᶠ i in Filter.atTop,
            (((K (u + σ i • u') (v + σ i • v') - K (u + σ i • u') v) /
                (σ i : EReal)).toReal : ℝ) ≤
              Kdir 0 v' + ε :=
        eventually_movingSecondIncrement_le_axis_add
          (C := C) (D := D) (K := K) (Kdir := Kdir)
          hC_open hD_open hC_conv hD_conv hK hFinite hu hv
          hAxisSecond hσpos hσle hσtendsto hu' hv' hε
      filter_upwards [hAxisUpper, hMovedUpper] with i hiAxis hiMoved
      rcases
          mixedQuotient_eq_axis_add_moved
            (C := C) (D := D) (K := K)
            hC_conv hD_conv hFinite hu hv
            (t := σ i) (hσpos i) (hσle i) hu' hv' with
        ⟨hFirstSplit, _hSecondSplit⟩
      -- The symmetric decomposition through the moved second increment gives the upper bound.
      have hSplit := hKdir_split u' v'
      have hUpper :
          (((K (u + σ i • u') v - K u v) / (σ i : EReal)).toReal : ℝ) +
              (((K (u + σ i • u') (v + σ i • v') - K (u + σ i • u') v) /
                  (σ i : EReal)).toReal : ℝ) <
            b := by
        dsimp [ε] at hiAxis hiMoved ⊢
        linarith
      simpa [hFirstSplit] using hUpper
  -- Remove the finite prefix that was only introduced to enforce the short-step hypotheses globally.
  exact (Filter.tendsto_add_atTop_iff_nat N).1 (by simpa [σ] using hShifted)

/-- For a globally concave-convex extended-real kernel finite on an open convex product,
the real mixed quotient tends from the right to `Kdir u' v'` on admissible translated directions
when `Kdir` gives the axis limits and splits as the sum of its axis values. -/
lemma tendsto_directionalDifferenceQuotient_toReal_split
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ((∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v)))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    (hAxisFirst :
      ∀ u'', HasDirectionalLimit K u v u'' 0 (Kdir u'' 0 : EReal))
    (hAxisSecond :
      ∀ v'', HasDirectionalLimit K u v 0 v'' (Kdir 0 v'' : EReal))
    (hKdir_split : ∀ u'' v'', Kdir u'' v'' = Kdir u'' 0 + Kdir 0 v'')
    {u' : Fin m → ℝ}
    (hu' : u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    {v' : Fin n → ℝ}
    (hv' : v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ))) :
    Filter.Tendsto
      (fun t : ℝ => (directionalDifferenceQuotient K u v u' v' t).toReal)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (Kdir u' v')) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro τ hτWithin
  -- The sequential null-sequence lemma already gives the mixed limit on every admissible pair.
  exact tendsto_split_along_pos_nullSeq
      (C := C) (D := D) (K := K) (Kdir := Kdir)
      hC_open hD_open hC_conv hD_conv hK hFinite hu hv
      hAxisFirst hAxisSecond hKdir_split hτWithin hu' hv'

/-- On a finite open convex product, the real mixed quotient in direction `(u', v')`
eventually equals `1 / ρ` times the quotient in the admissible scaled direction
`(ρ • u', ρ • v')` at step `t / ρ`, as the step tends to zero through positive values. -/
lemma directionalDifferenceQuotient_toReal_rescale
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (_hC_open : IsOpen C) (_hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D)
    {u' : Fin m → ℝ} {v' : Fin n → ℝ}
    {ρ : ℝ} (hρpos : 0 < ρ)
    (huρ : ρ • u' ∈ ({u'' : Fin m → ℝ | u + u'' ∈ C} : Set (Fin m → ℝ)))
    (hvρ : ρ • v' ∈ ({v'' : Fin n → ℝ | v + v'' ∈ D} : Set (Fin n → ℝ))) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      (directionalDifferenceQuotient K u v u' v' t).toReal =
        (1 / ρ) *
          (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal := by
  have hLtRho : Set.Iio ρ ∈ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio ρ, Iio_mem_nhds hρpos, ?_⟩
    intro t ht
    exact ht.1
  filter_upwards [self_mem_nhdsWithin, hLtRho] with t ht_pos ht_lt
  have hρne : ρ ≠ 0 := hρpos.ne'
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_div_pos : 0 < t / ρ := div_pos ht_pos hρpos
  have ht_div_le : t / ρ ≤ 1 := by
    rw [div_le_one hρpos]
    exact le_of_lt ht_lt
  have hStepU :
      u + (t / ρ) • (ρ • u') = u + t • u' := by
    have hmul : (t / ρ) * ρ = t := by
      field_simp [hρne]
    calc
      u + (t / ρ) • (ρ • u') = u + (((t / ρ) * ρ) • u') := by rw [smul_smul]
      _ = u + t • u' := by simp [hmul]
  have hStepV :
      v + (t / ρ) • (ρ • v') = v + t • v' := by
    have hmul : (t / ρ) * ρ = t := by
      field_simp [hρne]
    calc
      v + (t / ρ) • (ρ • v') = v + (((t / ρ) * ρ) • v') := by rw [smul_smul]
      _ = v + t • v' := by simp [hmul]
  have hMixedFinite :
      K (u + t • u') (v + t • v') ≠ (⊤ : EReal) ∧
        K (u + t • u') (v + t • v') ≠ (⊥ : EReal) := by
    -- The rescaled admissible step lands at the same mixed point as the original quotient.
    rw [← hStepU, ← hStepV]
    exact hFinite _ (hC_conv.add_smul_mem hu huρ ⟨ht_div_pos.le, ht_div_le⟩)
      _ (hD_conv.add_smul_mem hv hvρ ⟨ht_div_pos.le, ht_div_le⟩)
  have hBaseFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal) := hFinite u hu v hv
  have hOrigReal :
      (directionalDifferenceQuotient K u v u' v' t).toReal =
        ((K (u + t • u') (v + t • v')).toReal - (K u v).toReal) / t := by
    rw [directionalDifferenceQuotient, EReal.div_eq_inv_mul, EReal.toReal_mul]
    rw [EReal.toReal_sub hMixedFinite.1 hMixedFinite.2 hBaseFinite.1 hBaseFinite.2]
    have hInv : ((t : EReal)⁻¹).toReal = t⁻¹ := by
      rw [← EReal.coe_inv]
      simp
    rw [hInv]
    ring
  have hScaledReal :
      (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal =
        ((K (u + t • u') (v + t • v')).toReal - (K u v).toReal) / (t / ρ) := by
    rw [directionalDifferenceQuotient, hStepU, hStepV, EReal.div_eq_inv_mul,
      EReal.toReal_mul]
    rw [EReal.toReal_sub hMixedFinite.1 hMixedFinite.2 hBaseFinite.1 hBaseFinite.2]
    have hInv : (((t / ρ : ℝ) : EReal)⁻¹).toReal = (t / ρ)⁻¹ := by
      rw [← EReal.coe_inv]
      simp
    rw [hInv]
    ring
  -- Both sides reduce to the same explicit real quotient after canceling the factor `ρ`.
  rw [hOrigReal, hScaledReal]
  field_simp [hρne, ht_ne]

/-- If `L` agrees with a split kernel `Kdir` on the first axis over `CU` and its
second marginal equals `Kdir 0 v'` on `CU × DV`, then `L` and `Kdir` agree on that product. -/
lemma eqOn_split_of_secondMarginal
    {E F G : Type*} [Zero E] [Zero F] [AddCommGroup G]
    {CU : Set E} {DV : Set F}
    {L Kdir : E → F → G}
    (hAxisFirst : ∀ u' ∈ CU, L u' 0 = Kdir u' 0)
    (hSecondMarginal :
      ∀ u' ∈ CU, ∀ v' ∈ DV, L u' v' - L u' 0 = Kdir 0 v')
    (hSplit : ∀ u' v', Kdir u' v' = Kdir u' 0 + Kdir 0 v') :
    ∀ u' ∈ CU, ∀ v' ∈ DV, L u' v' = Kdir u' v' := by
  intro u' hu' v' hv'
  rw [hSplit, ← hAxisFirst u' hu', add_comm]
  exact sub_eq_iff_eq_add.mp (hSecondMarginal u' hu' v' hv')

/-- If `L` agrees with a split kernel `Kdir` on the second axis over `DV` and its
first marginal equals `Kdir u' 0` on `CU × DV`, then `L` and `Kdir` agree on that product. -/
lemma eqOn_split_of_firstMarginal
    {E F G : Type*} [Zero E] [Zero F] [AddCommGroup G]
    {CU : Set E} {DV : Set F}
    {L Kdir : E → F → G}
    (hAxisSecond : ∀ v' ∈ DV, L 0 v' = Kdir 0 v')
    (hFirstMarginal :
      ∀ u' ∈ CU, ∀ v' ∈ DV, L u' v' - L 0 v' = Kdir u' 0)
    (hSplit : ∀ u' v', Kdir u' v' = Kdir u' 0 + Kdir 0 v') :
    ∀ u' ∈ CU, ∀ v' ∈ DV, L u' v' = Kdir u' v' := by
  intro u' hu' v' hv'
  rw [hSplit, ← hAxisSecond v' hv']
  exact sub_eq_iff_eq_add.mp (hFirstMarginal u' hu' v' hv')

private theorem sliceDerivative_finite {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {C : Set (Fin n → ℝ)} (hC : IsOpen C)
    (hFinite : ∀ x ∈ C, f x ≠ ⊤ ∧ f x ≠ ⊥) {x : Fin n → ℝ} (hx : x ∈ C) :
    ∀ d, upperDirectionalDerivativeAt f x d ≠ ⊤ ∧
      upperDirectionalDerivativeAt f x d ≠ ⊥ := by
  have hSubset : C ⊆ finite_domain f := fun y hy => mem_finite_domain_iff.mpr (hFinite y hy)
  have hxFinite : x ∈ interior (finite_domain f) :=
    interior_maximal hSubset hC hx
  have hp := properExtendedRealFunctionOfConvexInteriorFiniteDomain f x
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf) hxFinite
  have hProper : ProperConvexFunctionOn Set.univ f := by
    refine ⟨hf, (nonempty_epigraph_iff_nonempty_effectiveDomain Set.univ f).mpr ?_,
      fun y _ => hp.ne_bot y⟩
    simpa only [effectiveDomain_univ_eq_effective_domain] using hp.effective_domain_nonempty
  have hxEff : x ∈ interior (effectiveDomain Set.univ f) := by
    rw [effectiveDomain_univ_eq_effective_domain]
    exact interior_mono (fun _ hy => hy.1) hxFinite
  exact (ERealConvex.subdifferential_domain_spec f hProper x).2.2.2 hxEff

private theorem convexOn_toReal_of_finite {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) (hFinite : ∀ x, f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ConvexOn ℝ Set.univ (fun x => (f x).toReal) := by
  have hDom : effectiveDomain Set.univ f = Set.univ := by
    ext x
    simp [effectiveDomain_eq, lt_top_iff_ne_top, (hFinite x).1]
  have hProper : ProperConvexFunctionOn Set.univ f := by
    refine (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite Set.univ f).mpr
      ⟨hf, ?_, fun x _ => ⟨(hFinite x).2, (hFinite x).1⟩⟩
    rw [hDom]
    exact ⟨0, Set.mem_univ _⟩
  simpa only [hDom] using convexOn_toReal_effectiveDomain hProper

/-- At every point of an open convex product where an extended-real saddle kernel is finite,
all right directional limits are finite. If the negated first slices and the second slices
have globally convex epigraphs, these limits form a positively homogeneous, real
concave-convex kernel equal to the sum of its two axis values. -/
theorem exists_split_directionalKernel
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : (∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -K u v)) ∧
      ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => K u v))
    (hFinite :
      ∀ u ∈ C, ∀ v ∈ D, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ∈ C) (hv : v ∈ D) :
    ∃ Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ,
      (∀ u' v', HasDirectionalLimit K u v u' v' (Kdir u' v' : EReal)) ∧
      (∀ (u' : Fin m → ℝ) (v' : Fin n → ℝ) (t : ℝ), 0 < t →
        Kdir (t • u') (t • v') = t * Kdir u' v') ∧
      IsRealConcaveConvexOn (Set.univ : Set (Fin m → ℝ))
        (Set.univ : Set (Fin n → ℝ)) Kdir ∧
      ∀ u' v', Kdir u' v' = Kdir u' 0 + Kdir 0 v' := by
  let f : (Fin m → ℝ) → EReal := fun x => -K x v
  let g : (Fin n → ℝ) → EReal := K u
  let Df := upperDirectionalDerivativeAt f u
  let Dg := upperDirectionalDerivativeAt g v
  let Kdir : (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun d e => -(Df d).toReal + (Dg e).toReal
  have hFirstFinite : ∀ x ∈ C, f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    intro x hx
    have h := hFinite x hx v hv
    exact ⟨by simpa [f] using h.2, by simpa [f] using h.1⟩
  have hBase := hFinite u hu v hv
  have hDfFinite : ∀ d, Df d ≠ ⊤ ∧ Df d ≠ ⊥ :=
    sliceDerivative_finite (hK.1 v) hC_open hFirstFinite hu
  have hDgFinite : ∀ e, Dg e ≠ ⊤ ∧ Dg e ≠ ⊥ :=
    sliceDerivative_finite (hK.2 u) hD_open (hFinite u hu) hv
  obtain ⟨hFirstLimit, hDfPos, hDfConv, hDfZero, _⟩ :=
    convex_directionalDerivative_monotone_exists_and_sublinear f (hK.1 v) u (hFirstFinite u hu)
  obtain ⟨hSecondLimit, hDgPos, hDgConv, hDgZero, _⟩ :=
    convex_directionalDerivative_monotone_exists_and_sublinear g (hK.2 u) v hBase
  have hFirstAxis (d : Fin m → ℝ) : Kdir d 0 = -(Df d).toReal := by
    simp [Kdir, show Dg 0 = 0 from hDgZero]
  have hSecondAxis (e : Fin n → ℝ) : Kdir 0 e = (Dg e).toReal := by
    simp [Kdir, show Df 0 = 0 from hDfZero]
  have hKdir_split (d : Fin m → ℝ) (e : Fin n → ℝ) :
      Kdir d e = Kdir d 0 + Kdir 0 e := by
    rw [hFirstAxis, hSecondAxis]
  have hKdir_pos (d : Fin m → ℝ) (e : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
      Kdir (t • d) (t • e) = t * Kdir d e := by
    have hFirst := congrArg EReal.toReal (hDfPos d t ht)
    have hSecond := congrArg EReal.toReal (hDgPos e t ht)
    have hDfScale : (Df (t • d)).toReal = t * (Df d).toReal := by
      simpa [Df, EReal.toReal_mul, EReal.toReal_coe, ht.le] using hFirst
    have hDgScale : (Dg (t • e)).toReal = t * (Dg e).toReal := by
      simpa [Dg, EReal.toReal_mul, EReal.toReal_coe, ht.le] using hSecond
    dsimp only [Kdir]
    rw [hDfScale, hDgScale]
    ring
  have hKdir_cc : IsRealConcaveConvexOn Set.univ Set.univ Kdir := by
    have hDfReal : ConvexOn ℝ Set.univ (fun d => (Df d).toReal) :=
      convexOn_toReal_of_finite hDfConv hDfFinite
    have hDgReal : ConvexOn ℝ Set.univ (fun e => (Dg e).toReal) :=
      convexOn_toReal_of_finite hDgConv hDgFinite
    constructor
    · intro e _
      exact hDfReal.neg.add_const ((Dg e).toReal)
    · intro d _
      have hSlice : Kdir d = (fun e => (Dg e).toReal + -(Df d).toReal) := by
        funext e
        exact add_comm _ _
      rw [hSlice]
      exact hDgReal.add_const (-(Df d).toReal)
  have hAxisFirst (d : Fin m → ℝ) : HasDirectionalLimit K u v d 0 (Kdir d 0 : EReal) := by
    refine ⟨hBase.1, hBase.2, ?_⟩
    have hLimit := (hFirstLimit d).2.1.neg
    have hQuotient :
        (fun t => -directionalDifferenceQuotientAt f u d t) =ᶠ[
          nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] directionalDifferenceQuotient K u v d 0 := by
      filter_upwards with t
      rw [directionalDifferenceQuotientAt, directionalDifferenceQuotient,
        EReal.div_eq_inv_mul, neg_mul_eq_mul_neg]
      rw [EReal.neg_sub (Or.inr (hFirstFinite u hu).2) (Or.inr (hFirstFinite u hu).1)]
      rw [← EReal.div_eq_inv_mul]
      simp [f, sub_eq_add_neg]
    rw [hFirstAxis, EReal.coe_neg, EReal.coe_toReal (hDfFinite d).1 (hDfFinite d).2]
    exact hLimit.congr' hQuotient
  have hAxisSecond (e : Fin n → ℝ) : HasDirectionalLimit K u v 0 e (Kdir 0 e : EReal) := by
    refine ⟨hBase.1, hBase.2, ?_⟩
    have hQuotient :
        directionalDifferenceQuotientAt g v e = directionalDifferenceQuotient K u v 0 e := by
      funext t
      simp [directionalDifferenceQuotientAt, directionalDifferenceQuotient, g]
    rw [hSecondAxis, EReal.coe_toReal (hDgFinite e).1 (hDgFinite e).2, ← hQuotient]
    exact (hSecondLimit e).2.1
  refine ⟨Kdir, ?_, hKdir_pos, hKdir_cc, hKdir_split⟩
  intro u' v'
  by_cases hv' : v' = 0
  · simpa [hv'] using hAxisFirst u'
  by_cases hu' : u' = 0
  · simpa [hu'] using hAxisSecond v'
  rcases
      exists_pos_add_smul_mem_prod_of_isOpen
        (C := C) (D := D) hC_open hD_open hu hv u' v' with
    ⟨ρ, hρpos, huρ, hvρ⟩
  have hScaledReal :
      Filter.Tendsto
        (fun t : ℝ =>
          (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') t).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (Kdir (ρ • u') (ρ • v'))) :=
    tendsto_directionalDifferenceQuotient_toReal_split
      (C := C) (D := D) (K := K) (Kdir := Kdir)
      hC_open hD_open hC_conv hD_conv hK hFinite hu hv
      hAxisFirst hAxisSecond hKdir_split huρ hvρ
  have hDivWithin :
      Filter.Tendsto
        (fun t : ℝ => t / ρ)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
    -- Dividing the step by a fixed positive scalar preserves the right-hand approach to `0`.
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ => t / ρ) ?_ ?_
    · have hDivNhds :
          Filter.Tendsto (fun t : ℝ => t / ρ) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
        have hDivAt : ContinuousAt (fun t : ℝ => t / ρ) (0 : ℝ) :=
          ContinuousAt.div_const continuousAt_id ρ
        simpa [zero_div] using hDivAt.tendsto
      exact hDivNhds.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hρpos
  have hScaledComposed :
      Filter.Tendsto
        (fun t : ℝ =>
          (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (Kdir (ρ • u') (ρ • v'))) :=
    hScaledReal.comp hDivWithin
  have hRealTransport :
      Filter.Tendsto
        (fun t : ℝ =>
          (1 / ρ) *
            (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (Kdir u' v')) := by
    have hScaledMul :
        Filter.Tendsto
          (fun t : ℝ =>
            (1 / ρ) *
              (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds ((1 / ρ) * Kdir (ρ • u') (ρ • v'))) :=
      Filter.Tendsto.const_mul (1 / ρ) hScaledComposed
    have hScaleCancel : ρ⁻¹ * Kdir (ρ • u') (ρ • v') = Kdir u' v' := by
      rw [hKdir_pos u' v' ρ hρpos]
      field_simp [hρpos.ne']
    simpa [hScaleCancel] using hScaledMul
  have hReparam :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        (directionalDifferenceQuotient K u v u' v' t).toReal =
          (1 / ρ) *
            (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal :=
    directionalDifferenceQuotient_toReal_rescale
      (C := C) (D := D) (K := K)
      hC_open hD_open hC_conv hD_conv hFinite hu hv hρpos huρ hvρ
  have hRealTendsto :
      Filter.Tendsto
        (fun t : ℝ => (directionalDifferenceQuotient K u v u' v' t).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (Kdir u' v')) :=
    Filter.Tendsto.congr'
      ((show
          (fun t : ℝ => (directionalDifferenceQuotient K u v u' v' t).toReal) =ᶠ[
            nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))]
            (fun t : ℝ =>
              (1 / ρ) *
                (directionalDifferenceQuotient K u v (ρ • u') (ρ • v') (t / ρ)).toReal) from
          hReparam).symm)
      hRealTransport
  have hLtRho : Set.Iio ρ ∈ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hρpos)
  have hQuotEq :
      (fun t => ((directionalDifferenceQuotient K u v u' v' t).toReal : EReal)) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] directionalDifferenceQuotient K u v u' v' := by
    filter_upwards [self_mem_nhdsWithin, hLtRho] with t ht htρ
    have hstep : t / ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos ht hρpos).le, (div_le_one hρpos).mpr htρ.le⟩
    have hmul : (t / ρ) * ρ = t := by field_simp [hρpos.ne']
    have hU : u + t • u' ∈ C := by
      simpa only [smul_smul, hmul] using hC_conv.add_smul_mem hu huρ hstep
    have hV : v + t • v' ∈ D := by
      simpa only [smul_smul, hmul] using hD_conv.add_smul_mem hv hvρ hstep
    have hq := finiteQuotient_eq_coe t (hFinite _ hU _ hV) hBase
    change (((((K (u + t • u') (v + t • v') - K u v) / (t : EReal)).toReal) : ℝ) : EReal)
      = (K (u + t • u') (v + t • v') - K u v) / (t : EReal)
    rw [hq, EReal.toReal_coe]
  exact ⟨hBase.1, hBase.2, ((EReal.tendsto_coe).2 hRealTendsto).congr' hQuotEq⟩

end Bifunction
