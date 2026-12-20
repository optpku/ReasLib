/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension.LowerSections
public import ReasLib.Analysis.Convex.Minimax

/-!
# Saddle points and the lower simple extension

The lower simple extension of a continuous real concave-convex kernel
on a product of nonempty closed convex sets is fixed by both partial
closures. Its effective coordinate domains are the two constraint
sets, and any saddle point of the extension belongs to their product.
When both sets are also bounded, the kernel on the product attains a
saddle point by Sion's minimax theorem.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 37.
-/

@[expose] public noncomputable section

namespace Bifunction

/-- The first coordinates whose entire row avoids bottom are exactly the first constraint set. -/
theorem lowerExtension_rowsAboveBot {U V : Type*} {C : Set U} {D : Set V}
    (hD : D.Nonempty) (J : U → V → ℝ) :
    {u | ∀ v, (⊥ : EReal) < lowerSimpleExtensionOfReal C D J u v} = C := by
  ext u
  by_cases hu : u ∈ C
  · refine iff_of_true (fun v => ?_) hu
    by_cases hv : v ∈ D <;> simp [lowerSimpleExtensionOfReal, lowerSimpleExtension,
      erealOfRealBifunction, hu, hv]
  · refine iff_of_false (fun h => ?_) hu
    simpa [lowerSimpleExtensionOfReal, lowerSimpleExtension, hu] using h hD.choose

/-- The second coordinates whose entire column avoids top are exactly the second constraint set. -/
theorem lowerExtension_colsBelowTop {U V : Type*} {C : Set U} {D : Set V}
    (hC : C.Nonempty) (J : U → V → ℝ) :
    {v | ∀ u, lowerSimpleExtensionOfReal C D J u v < (⊤ : EReal)} = D := by
  ext v
  by_cases hv : v ∈ D
  · refine iff_of_true (fun u => ?_) hv
    by_cases hu : u ∈ C <;> simp [lowerSimpleExtensionOfReal, lowerSimpleExtension,
      erealOfRealBifunction, hu, hv]
  · refine iff_of_false (fun h => ?_) hv
    simpa [lowerSimpleExtensionOfReal, lowerSimpleExtension, hC.choose_spec, hv] using h hC.choose

/-- A saddle point of the ambient simple extension belongs to the original product. -/
theorem lowerExtension_saddle_mem {U V : Type*} {C : Set U} {D : Set V}
    (hC : C.Nonempty) (hD : D.Nonempty) (J : U → V → ℝ) {u : U} {v : V}
    (hs : IsSaddlePoint (lowerSimpleExtensionOfReal C D J) u v) : u ∈ C ∧ v ∈ D := by
  obtain ⟨u₀, hu₀⟩ := hC
  obtain ⟨v₀, hv₀⟩ := hD
  have hu : u ∈ C := by
    by_contra hout
    by_cases hv : v ∈ D <;> simpa [lowerSimpleExtensionOfReal, lowerSimpleExtension,
      erealOfRealBifunction, hout, hu₀, hv] using hs.1 u₀
  refine ⟨hu, ?_⟩
  by_contra hout
  simpa [lowerSimpleExtensionOfReal, lowerSimpleExtension, erealOfRealBifunction,
    hu, hv₀, hout] using hs.2 v₀

/-- For continuous finite concave-convex data on a closed convex product, the ambient
lower extension is concave-convex and fixed by each partial closure. Its two effective
coordinate domains have a nonempty product whenever the constraint sets do. -/
theorem lowerExtension_closed_proper {m n : ℕ} {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)} {J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hCc : IsClosed C) (hDc : IsClosed D)
    (hCv : Convex ℝ C) (hDv : Convex ℝ D)
    (hj : ContinuousOn (fun p => J p.1 p.2) (C ×ˢ D))
    (hcc : IsConcaveConvexOn C D (erealOfRealBifunction J)) :
    let K := lowerSimpleExtensionOfReal C D J
    IsConcaveConvexOn Set.univ Set.univ K ∧ concaveClosureInFirst K = K ∧
      convexClosureInSecond K = K ∧
      ({u | ∀ v, (⊥ : EReal) < K u v} ×ˢ {v | ∀ u, K u v < ⊤}).Nonempty := by
  intro K
  have row (u) : ERealFunction.IsJensenConvexOn Set.univ (K u) ∧ LowerSemicontinuous (K u) := by
    by_cases hu : u ∈ C
    · exact lowerExtension_secondSection_convex_lsc hDc hDv hj hcc hu
    · have heq : K u = fun _ => (⊥ : EReal) := by
        funext v
        simp [K, lowerSimpleExtensionOfReal, lowerSimpleExtension, hu]
      rw [heq]
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ => bot_le, lowerSemicontinuous_const⟩
  refine ⟨⟨fun v _ => lowerExtension_firstSections_concave hCv hcc v, fun u _ => (row u).1⟩,
    ?_, ?_, ?_⟩
  · funext u v
    by_cases hv : v ∈ D
    · exact lowerExtension_firstClosure_eq_on_dual hCc hj hv u
    · exact lowerExtension_firstClosure_eq_off_dual hCc hv u
  · funext u v
    exact congrFun (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous (row u).2) v
  · change ({u | ∀ v, (⊥ : EReal) < lowerSimpleExtensionOfReal C D J u v} ×ˢ
      {v | ∀ u, lowerSimpleExtensionOfReal C D J u v < ⊤}).Nonempty
    rw [lowerExtension_rowsAboveBot hDne, lowerExtension_colsBelowTop hCne]
    exact hCne.prod hDne

/-- A continuous finite concave-convex kernel on a nonempty closed bounded convex product attains a saddle point. -/
theorem compact_concave_convex_saddle
    {m n : ℕ} {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    (hCclosed : IsClosed C) (hDclosed : IsClosed D)
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hCbdd : Bornology.IsBounded C) (hDbdd : Bornology.IsBounded D)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hJcont : ContinuousOn (fun p : (Fin m → ℝ) × (Fin n → ℝ) => J p.1 p.2) (C ×ˢ D))
    (hJcc : IsConcaveConvexOn C D (fun u v => ((J u v : ℝ) : EReal))) :
    ∃ u : C, ∃ v : D, IsSaddlePoint (C := C) (D := D) (fun u v => ((J u.1 v.1 : ℝ) : EReal)) u v := by
  apply Sion.exists_subtype_saddlePoint_of_continuousOn hCne hDne
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hCclosed, hCbdd⟩)
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hDclosed, hDbdd⟩) hJcont
  · intro v hv
    refine ⟨hCconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hJcc.1 v hv hx hy ha hb hab (hCconv hx hy ha hb hab)
    simpa only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using h
  · intro u hu
    refine ⟨hDconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hJcc.2 u hu hx hy ha hb hab (hDconv hx hy ha hb hab)
    simpa only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using h

end Bifunction
