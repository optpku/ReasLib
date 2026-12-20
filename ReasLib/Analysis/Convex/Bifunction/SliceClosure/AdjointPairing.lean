/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Analysis.Convex.Bifunction.Graph
public import ReasLib.Analysis.Convex.Bifunction.Pairing
public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate
import ReasLib.Analysis.Convex.LinearImage

/-!
# The adjoint pairing as a first-section closure

For a jointly Jensen-convex bifunction that avoids negative infinity,
the second-variable Fenchel conjugate is concave in the first variable.
This follows by projecting the joint objective after subtracting the
dual linear pairing. The coordinate adjoint pairing is the concave
biconjugate of that first-variable section, hence its canonical
concave closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

/-- A globally Jensen-concave first section without top values is concave in the scalar
epigraph sense, so its double concave conjugate is its canonical concave closure. -/
theorem Bifunction.concaveFunction_of_firstSection_jensen
    {m n : ℕ}
    {K1 : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {xStar : Fin n → ℝ}
    (hSection :
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ)) (fun u : Fin m → ℝ => K1 u xStar))
    (hNoTop : ∀ u : Fin m → ℝ, K1 u xStar ≠ ⊤) :
    ConcaveFunction (fun u : Fin m → ℝ => K1 u xStar) := by
  -- Step 1: reinterpret the univ-domain Jensen inequality as convexity of the negated
  -- section. The added `⊤`-avoidance hypothesis is exactly what lets `EReal.neg_add`
  -- distribute across the weighted sum without hitting exceptional branches.
  unfold ConcaveFunction
  refine (convexFunctionOn_iff_segment_inequality convex_univ
    (fun u _ => by simpa using hNoTop u)).2 ?_
  intro x _ y _ b hb_pos hb_lt
  let a : ℝ := 1 - b
  have ha : 0 ≤ a := sub_nonneg.mpr hb_lt.le
  have hb : 0 ≤ b := hb_pos.le
  have hab : a + b = 1 := sub_add_cancel 1 b
  change -K1 (a • x + b • y) xStar ≤
    (a : EReal) * (-K1 x xStar) + (b : EReal) * (-K1 y xStar)
  have hConc :
      (a : EReal) * K1 x xStar + (b : EReal) * K1 y xStar ≤
        K1 (a • x + b • y) xStar :=
    hSection (x := x) (y := y) (by simp) (by simp) ha hb hab (by simp)
  have hTerm1_ne_top : (a : EReal) * K1 x xStar ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot a), Or.inl ?_, Or.inl (EReal.coe_ne_top a), ?_⟩
    · exact_mod_cast ha
    · by_cases hZero : a = 0
      · left
        simp [hZero]
      · right
        exact hNoTop x
  have hTerm2_ne_top : (b : EReal) * K1 y xStar ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot b), Or.inl ?_, Or.inl (EReal.coe_ne_top b), ?_⟩
    · exact_mod_cast hb
    · by_cases hZero : b = 0
      · left
        simp [hZero]
      · right
        exact hNoTop y
  have hNegJensen :
      -K1 (a • x + b • y) xStar ≤
        -((a : EReal) * K1 x xStar + (b : EReal) * K1 y xStar) := by
    simpa using (EReal.neg_le_neg_iff.2 hConc)
  have hNegWeighted :
      -((a : EReal) * K1 x xStar + (b : EReal) * K1 y xStar) =
        (a : EReal) * (-K1 x xStar) + (b : EReal) * (-K1 y xStar) := by
    -- Step 2: with both weighted terms away from `⊤`, negation distributes over the sum.
    have hNegAdd :=
      EReal.neg_add (x := (a : EReal) * K1 x xStar) (y := (b : EReal) * K1 y xStar)
        (Or.inr hTerm2_ne_top) (Or.inl hTerm1_ne_top)
    simpa [sub_eq_add_neg, mul_neg, neg_mul, add_comm] using hNegAdd
  -- Step 3: chaining the negated Jensen inequality with the exact negated-sum rewrite yields
  -- the convexity inequality for the negated section.
  calc
    -K1 (a • x + b • y) xStar ≤ -((a : EReal) * K1 x xStar + (b : EReal) * K1 y xStar) :=
      hNegJensen
    _ = (a : EReal) * (-K1 x xStar) + (b : EReal) * (-K1 y xStar) := hNegWeighted

private theorem neg_fenchelPairing_concaveSection_convex
    {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hGraph : Bifunction.IsGraphConvex F) (hNoBot : ∀ u x, F u x ≠ ⊥)
    (xStar : Fin n → ℝ) :
    ConvexFunction (fun u => -ERealConvex.fenchelConjugate (F u) xStar) := by
  let g := bifunctionGraphFunction F
  have hg : ConvexFunction g := by
    refine (convexFunctionOn_iff_segment_inequality convex_univ
      (fun z _ => hNoBot (projXLinearMap z) (projLamLinearMap z))).2 ?_
    intro x hx y hy t ht0 ht1
    exact hGraph hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t) (Set.mem_univ _)
  let l : (Fin (m + n) → ℝ) →ₗ[ℝ] ℝ :=
    ((dotProductBilin ℝ ℝ).flip xStar).comp projLamLinearMap
  let G : (Fin (m + n) → ℝ) → EReal := fun z => g z - ↑(l z)
  -- The epigraph of the tilted graph is the preimage under a linear shear.
  let shear : ((Fin (m + n) → ℝ) × ℝ) →ₗ[ℝ] ((Fin (m + n) → ℝ) × ℝ) :=
    (LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ _ _ + l.comp (LinearMap.fst ℝ _ _))
  have hEpi : epigraph Set.univ G = shear ⁻¹' epigraph Set.univ g := by
    ext ⟨z, r⟩
    change (z, r) ∈ epigraph Set.univ G ↔ (z, r + l z) ∈ epigraph Set.univ g
    rw [mem_epigraph_univ_iff, mem_epigraph_univ_iff, EReal.coe_add]
    exact EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hG : ConvexFunction G := by
    change Convex ℝ (epigraph Set.univ G)
    rw [hEpi]
    exact hg.linear_preimage shear
  have hProj := convexFunctionOn_inf_fiber_linearMap (projXLinearMap (n := m) (m := n)) G hG
  -- The prefix fiber consists of the concatenations of the parameter with all second coordinates.
  have hFiber (u : Fin m → ℝ) :
      {z : EReal | ∃ w, projXLinearMap w = u ∧ z = G w} =
        Set.range (fun x : Fin n → ℝ => F u x - ↑(x ⬝ᵥ xStar)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨projLamLinearMap w, ?_⟩
      change F u (projLamLinearMap w) - ↑(projLamLinearMap w ⬝ᵥ xStar) =
        F (projXLinearMap w) (projLamLinearMap w) - ↑(projLamLinearMap w ⬝ᵥ xStar)
      rw [hw]
    · rintro ⟨x, rfl⟩
      refine ⟨Fin.append u x, projXLinearMap_append u x, ?_⟩
      change F u x - ↑(x ⬝ᵥ xStar) =
        F (projXLinearMap (Fin.append u x)) (projLamLinearMap (Fin.append u x)) -
          ↑(projLamLinearMap (Fin.append u x) ⬝ᵥ xStar)
      rw [projXLinearMap_append, projLamLinearMap_append]
  simpa only [ConvexFunction, hFiber, sInf_range, ERealConvex.fenchelConjugate_eq_neg_iInf,
    neg_neg] using hProj

/-- For a Jensen-convex graph without bottom values, the coordinate adjoint pairing is the
canonical first-variable concave closure of the kernel representing the Fenchel pairing. -/
theorem Bifunction.adjointPairingCoord_eq_canonicalFirstClosure
    {m n : ℕ}
    {K1 : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF_graph : Bifunction.IsGraphConvex F)
    (hF_noBot : ∀ u x, F u x ≠ ⊥)
    (hPair :
      ∀ (u : Fin m → ℝ) (xStar : Fin n → ℝ),
        K1 u xStar = ERealConvex.fenchelConjugate (F u) xStar) :
    ∀ (u : Fin m → ℝ) (xStar : Fin n → ℝ),
      Bifunction.adjointPairingCoord F u xStar =
        Bifunction.canonicalConcaveClosureInFirst K1 u xStar := by
  intro u xStar
  have hSection : ConcaveFunction (fun v => ERealConvex.fenchelConjugate (F v) xStar) :=
    neg_fenchelPairing_concaveSection_convex hF_graph hF_noBot xStar
  have hSectionEq : (fun v => ERealConvex.fenchelConjugate (F v) xStar) =
      (fun v => K1 v xStar) :=
    funext fun v => (hPair v xStar).symm
  rw [Bifunction.adjointPairingCoord_eq_iteratedConjugate,
    ERealConvex.concaveBiconjugate_eq_closure hSection, hSectionEq]
  rfl
