/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Duality.FenchelCoordinate
public import ReasLib.Analysis.Convex.Conjugate.MixedSum
public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.FunctionClosure.ClosedConcave
import ReasLib.Data.EReal.Supremum
import Mathlib.Tactic.FinCases

/-!
# Attainment in Fenchel duality

The primal problem minimizes the difference between a proper convex function and
a proper concave function on their common effective domain. An exact
conjugate-of-sum formula at zero with an attaining split gives equality of
the primal and dual values and produces a dual maximizer.

For a closed convex–concave pair, intersecting relative interiors of the
effective domains of the conjugates give equality and a primal minimizer.
On the primal side, a polyhedral term requires only its effective domain to meet
the relative interior of the other term's effective domain for dual attainment
and equality. When both terms are polyhedral, intersection of their effective
domains suffices.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 31.
-/

public section

open scoped BigOperators Topology Pointwise

namespace ERealConvex

open Classical in
/-- The Fenchel primal objective is `f - g` on the intersection of the effective domains of
`f` and `-g`, and is positive infinity elsewhere. -/
@[expose] noncomputable def fenchelPrimalObjective {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) : EReal :=
  if x ∈ effectiveDomain Set.univ f ∩ effectiveDomain Set.univ (fun y => -g y) then
    f x - g x
  else
    ⊤

/-- For proper convex `f` and `-g`, the sum `f + (-g)` already takes value `⊤` off
the common effective domain. -/
private lemma fenchelPrimalObjective_eq_add {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x)) :
    fenchelPrimalObjective f g = fun x => f x + -g x := by
  classical
  funext x
  unfold fenchelPrimalObjective
  split_ifs with hx
  · rw [sub_eq_add_neg]
  · rw [Set.mem_inter_iff, not_and_or] at hx
    rcases hx with hx | hx
    · rw [not_mem_effectiveDomain_univ_imp_eq_top hx]
      exact (EReal.top_add_of_ne_bot (hg.2.2 x (Set.mem_univ x))).symm
    · rw [not_mem_effectiveDomain_univ_imp_eq_top hx]
      exact (EReal.add_top_of_ne_bot (hf.2.2 x (Set.mem_univ x))).symm

/-- An exact conjugate-of-sum formula at zero and an attaining split `(-p, p)` of zero
for the conjugates of `-g` and `f`, in that order, give equality of the Fenchel values
and a dual maximizer. -/
lemma fenchel_duality_of_conjugate_add_at_zero {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hConjSum0 :
        fenchelConjugate (fun x => f x + (-(g x))) 0 =
          infimal_convolution (fenchelConjugate (fun x => -(g x))) (fenchelConjugate f) 0)
    (hAttained0 :
        ∃ xStar : Fin n → ℝ,
          infimal_convolution (fenchelConjugate (fun x => -(g x))) (fenchelConjugate f) 0 =
            fenchelConjugate (fun x => -(g x)) (-xStar) + fenchelConjugate f xStar) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ xStar : Fin n → ℝ,
        (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar := by
  have hhStar := proper_fenchelConjugate_of_proper n hg
  have hfStar := proper_fenchelConjugate_of_proper n hf
  have hObj (p : Fin n → ℝ) :
      fenchelDualObjective f g p = -(fenchelConjugate (fun x => -g x) (-p) +
        fenchelConjugate f p) := by
    rw [fenchelDualObjective, concaveConjugate_eq_neg_fenchelConjugate]
    exact (EReal.neg_add (Or.inl (hhStar.2.2 (-p) (Set.mem_univ _)))
      (Or.inr (hfStar.2.2 p (Set.mem_univ _)))).symm
  have hConv :
      infimal_convolution (fenchelConjugate (fun x => -g x)) (fenchelConjugate f) 0 =
        ⨅ p, fenchelConjugate (fun x => -g x) (-p) + fenchelConjugate f p := by
    change (⨅ p : Fin n → ℝ, fenchelConjugate (fun x => -g x) p +
      fenchelConjugate f (0 - p)) = _
    refine (Equiv.neg (Fin n → ℝ)).iInf_congr fun p => ?_
    change fenchelConjugate (fun x => -g x) (- -p) + fenchelConjugate f (-p) =
      fenchelConjugate (fun x => -g x) p + fenchelConjugate f (0 - p)
    rw [neg_neg, zero_sub]
  have hDual :
      (⨆ p, fenchelDualObjective f g p) =
        -infimal_convolution (fenchelConjugate (fun x => -g x)) (fenchelConjugate f) 0 := by
    simp only [hObj, ereal_iSup_neg_eq_neg_iInf, hConv]
  constructor
  · rw [fenchelPrimalObjective_eq_add f g hf hg, hDual, ← hConjSum0,
      fenchelConjugate_zero_eq_neg_iInf, neg_neg]
  · obtain ⟨p, hp⟩ := hAttained0
    exact ⟨p, by rw [hDual, hp, hObj]⟩

/-- An exact conjugate-of-sum formula at zero with an attaining split `(-u, u)` for
the conjugates of `f` and `-g`, in that order, gives a maximizing dual variable `-u`. -/
private lemma fenchel_duality_of_conjugate_add_at_zero_swap {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hConjSum0 :
        fenchelConjugate (fun x => f x + (-(g x))) 0 =
          infimal_convolution (fenchelConjugate f) (fenchelConjugate (fun x => -(g x))) 0)
    (hAttained0 :
        ∃ u : Fin n → ℝ,
          infimal_convolution (fenchelConjugate f) (fenchelConjugate (fun x => -(g x))) 0 =
            fenchelConjugate f (-u) + fenchelConjugate (fun x => -(g x)) u) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ xStar : Fin n → ℝ,
        (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar := by
  have hSwap :
      infimal_convolution (fenchelConjugate (fun x => -g x)) (fenchelConjugate f) 0 =
        infimal_convolution (fenchelConjugate f) (fenchelConjugate (fun x => -g x)) 0 := by
    change (⨅ p : Fin n → ℝ, fenchelConjugate (fun x => -g x) p +
        fenchelConjugate f (0 - p)) =
      (⨅ p : Fin n → ℝ, fenchelConjugate f p + fenchelConjugate (fun x => -g x) (0 - p))
    refine (Equiv.neg (Fin n → ℝ)).iInf_congr fun p => ?_
    change fenchelConjugate f (-p) + fenchelConjugate (fun x => -g x) (0 - -p) =
      fenchelConjugate (fun x => -g x) p + fenchelConjugate f (0 - p)
    rw [zero_sub, neg_neg, zero_sub, add_comm]
  apply fenchel_duality_of_conjugate_add_at_zero f g hf hg (hConjSum0.trans hSwap.symm)
  obtain ⟨u, hu⟩ := hAttained0
  exact ⟨-u, by simpa only [hSwap, neg_neg, add_comm] using hu⟩

/-- For a closed proper convex `f` and a closed proper concave `g`, intersecting
relative interiors of the effective domains of the convex conjugate of `f` and the
negated concave conjugate of `g` give equality of the Fenchel values and primal attainment. -/
theorem fenchel_duality_primal_attained_of_conjugate_ri {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hfClosed : ERealFunction.ClosedConvexFunction f)
    (hgClosed : ClosedConcaveFunction g)
    (hri : Set.Nonempty
      (euclideanRelativeInterior_fin n (effectiveDomain Set.univ (fun p => -concaveConjugate g p)) ∩
        euclideanRelativeInterior_fin n (effectiveDomain Set.univ (fenchelConjugate f)))) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ x : Fin n → ℝ, (⨅ y, fenchelPrimalObjective f g y) = fenchelPrimalObjective f g x := by
  let fStar := fenchelConjugate f
  let gStar := concaveConjugate g
  let hStar := fun p => -gStar p
  have hfStar : ProperConvexFunctionOn Set.univ fStar :=
    proper_fenchelConjugate_of_proper n hf
  have hhStar : ProperConvexFunctionOn Set.univ hStar := by
    have heq : hStar = fun p => fenchelConjugate (fun x => -g x) (-p) := by
      funext p
      simp [hStar, gStar, concaveConjugate_eq_neg_fenchelConjugate]
    rw [heq]
    exact properConvexFunctionOn_precomp_linearEquiv (LinearEquiv.neg ℝ)
      (proper_fenchelConjugate_of_proper n hg)
  -- Apply exact convolution to the conjugate pair at zero.
  obtain ⟨p, hpH, hpF⟩ := hri
  let e := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
  have htoEuclidean (s : Set (Fin n → ℝ)) (hp : p ∈ euclideanRelativeInterior_fin n s) :
      e.symm p ∈ euclideanRelativeInterior n (WithLp.ofLp ⁻¹' s) := by
    have he : e.symm '' s = WithLp.ofLp ⁻¹' s :=
      e.image_symm_eq_preimage s
    rw [← he]
    exact mem_euclideanRelativeInterior_fin_iff.mp hp
  obtain ⟨hSum, hSplit⟩ :=
    conjugate_add_eq_infConv_of_common_ri hStar fStar hhStar hfStar
      ⟨e.symm p, htoEuclidean _ hpH, htoEuclidean _ hpF⟩
  have hZero :
      fenchelConjugate (fun x => fStar x + hStar x) 0 =
        infimal_convolution (fenchelConjugate hStar) (fenchelConjugate fStar) 0 := by
    simpa only [add_comm] using congrFun hSum 0
  have hAtt :
      ∃ y : Fin n → ℝ,
        infimal_convolution (fenchelConjugate hStar) (fenchelConjugate fStar) 0 =
          fenchelConjugate hStar (-y) + fenchelConjugate fStar y := by
    rcases hSplit 0 with htop | hmin
    · simpa only [zero_sub] using infimal_convolution.exists_minimizer_of_eq_top htop
    · simpa only [zero_sub] using hmin
  obtain ⟨hEq, x, hx⟩ :=
    fenchel_duality_of_conjugate_add_at_zero fStar gStar hfStar hhStar hZero hAtt
  -- Transport the two values and the maximizing point by biconjugacy.
  have hfBiconj : fenchelConjugate fStar = f :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n f hfClosed.2 hfClosed.1
      (fun y => hf.2.2 y (Set.mem_univ y))
  have hgBiconj : concaveConjugate gStar = g := by
    have htop (y : Fin n → ℝ) : g y ≠ ⊤ := by
      simpa using hg.2.2 y (Set.mem_univ y)
    exact (concaveBiconjugate_eq_closure hgClosed.1).trans
      ((closedConcaveFunction_iff_concaveClosure_eq_self hgClosed.1 htop).mp hgClosed)
  have hOrig (y : Fin n → ℝ) : fenchelDualObjective f g y = -fenchelPrimalObjective fStar gStar y := by
    rw [fenchelPrimalObjective_eq_add fStar gStar hfStar hhStar, fenchelDualObjective]
    change gStar y - fStar y = -(fStar y + -gStar y)
    simpa only [hStar, sub_eq_add_neg, neg_neg, add_comm] using
      (EReal.neg_add (Or.inl (hfStar.2.2 y (Set.mem_univ y)))
        (Or.inr (hhStar.2.2 y (Set.mem_univ y)))).symm
  have hConj (y : Fin n → ℝ) :
      fenchelDualObjective fStar gStar y = -fenchelPrimalObjective f g y := by
    rw [fenchelPrimalObjective_eq_add f g hf hg, fenchelDualObjective, hfBiconj, hgBiconj]
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using
      (EReal.neg_add (Or.inl (hf.2.2 y (Set.mem_univ y)))
        (Or.inr (hg.2.2 y (Set.mem_univ y)))).symm
  have hOrigVal := ereal_iSup_neg_eq_neg_iInf (fenchelPrimalObjective fStar gStar)
  have hConjVal := ereal_iSup_neg_eq_neg_iInf (fenchelPrimalObjective f g)
  simp only [hConj, hConjVal] at hEq hx
  refine ⟨?_, x, neg_injective hx⟩
  simp only [hOrig, hOrigVal, hEq, neg_neg]

/-- If `-g` is polyhedral and bottom-free and its effective domain meets the relative interior
of the effective domain of `f`, the Fenchel values agree and the dual supremum is attained. -/
private lemma fenchel_duality_of_polyhedral_concave {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hgPoly : (IsPolyhedralConvexFunction n (fun x => -g x) ∧ ∀ x, -g x ≠ (⊥ : EReal)))
    (hA_polyG : Set.Nonempty (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) ∩
      effectiveDomain Set.univ (fun x => -g x))) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ xStar : Fin n → ℝ,
        (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar := by
  classical
  -- The sum `h + f` equals the guarded primal objective under properness.
  let h : (Fin n → ℝ) → EReal := fun x => -(g x)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := hg
  rcases hgPoly with ⟨hPoly, _h_ne_bot⟩
  have hPoly' : IsPolyhedralConvexFunction n h := by
    simpa [h] using hPoly

  -- Use the family `(h, f)` with `k = 1`: index `0` is polyhedral and uses `dom`, index `1` uses `ri(dom)`.
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i => if i = 0 then h else f
  have hk : (1 : ℕ) ≤ 2 := by
    decide
  have hmPos : (0 : ℕ) < 2 := by
    decide
  have hpolyTwo :
      ∀ i : Fin 2, i.1 < 1 → IsPolyhedralConvexFunction n (fTwo i) := by
    intro i hi
    fin_cases i
    · simpa [fTwo] using hPoly'
    · have : ¬ (1 < 1) := Nat.lt_irrefl 1
      exact False.elim (this hi)
  have hproperTwo :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hh
    · simpa [fTwo] using hf

  -- Build the nonempty qualification set from `ri(dom f) ∩ dom g ≠ ∅`.
  rcases hA_polyG with ⟨x0, hx0riF, hx0DomG⟩
  have hx0DomH :
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) h := by
    simpa [h] using hx0DomG
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  let y0 : EuclideanSpace ℝ (Fin n) := e.symm x0
  have hPreimage_eq_image (C : Set (Fin n → ℝ)) :
      ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' C) = e.symm '' C := by
    ext y
    constructor
    · intro hy
      refine ⟨e y, hy, ?_⟩
      simp [e]
    · rintro ⟨x, hxC, rfl⟩
      simpa [e] using hxC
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
    refine ⟨y0, ?_⟩
    refine And.intro ?_ ?_
    · -- Dom-block: only index `0`, i.e. membership in `dom h`.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · -- `(y0 : Fin n → ℝ) = x0`.
        have hy0 : (y0 : Fin n → ℝ) = x0 := by
          simp [y0, e]
        -- Use the dom witness from the hypothesis.
        simpa [fTwo, hy0] using hx0DomH
      · have : ¬ (1 < 1) := Nat.lt_irrefl 1
        exact False.elim (this hi)
    · -- Ri-block: only index `1`, i.e. relative interior of `dom f`.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · -- Contradiction: `1 ≤ 0` is impossible.
        exact False.elim ((Nat.not_succ_le_zero 0) hi)
      · have hy0ri :
            y0 ∈ euclideanRelativeInterior n
              (e.symm '' effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) := by
          have := (mem_euclideanRelativeInterior_fin_iff
            (n := n)
            (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
            (x := x0)).1 hx0riF
          simpa [y0, e] using this
        simpa [hPreimage_eq_image, fTwo] using hy0ri

  -- Apply the polyhedral-prefix conjugation formula, then extract the needed bridge at `0` plus an attained decomposition.
  obtain ⟨hConjEq, hAttained⟩ :=
    _root_.ERealConvex.conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
      (f := fTwo) (k := 1) (hk := hk) (hmPos := hmPos) hpolyTwo hproperTwo hdomRiTwo
  have hConjEq0 :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
    simpa using congrArg (fun F => F 0) hConjEq
  have hInfConvFamilyEq :
      infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) := by
    have hConjTwo :
        (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
          (fun i : Fin 2 =>
            if i = 0 then fenchelConjugate h else fenchelConjugate f) := by
      funext i
      fin_cases i
      · simp [fTwo]
      · simp [fTwo]
    simpa [hConjTwo] using
      (infimal_convolution_eq_family_two
        (fenchelConjugate h) (fenchelConjugate f)).symm
  have hConjEq0' :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 := by
    simpa [hInfConvFamilyEq] using hConjEq0
  have hSumRewrite :
      (fun x => ∑ i : Fin 2, fTwo i x) = fun x => h x + f x := by
    funext x
    simp [fTwo, Fin.sum_univ_two]
  have hConjSum0 :
      fenchelConjugate (fun x => f x + (-(g x))) 0 =
        infimal_convolution (fenchelConjugate (fun x => -(g x))) (fenchelConjugate f) 0 := by
    -- Transport `hConjEq0'` through the `∑`-rewrite, then commute `h + f` into `f + h`.
    have hConjSum0_hf :
        fenchelConjugate (fun x => h x + f x) 0 =
          infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 := by
      simpa only [hSumRewrite] using hConjEq0'
    have hSwap : (fun x => f x + h x) = fun x => h x + f x := by
      funext x
      simp [add_comm]
    simpa [h, hSwap] using hConjSum0_hf

  -- Extract an attained decomposition of the binary infimal convolution at `0`.
  have hAtt0 := hAttained (0 : Fin n → ℝ)
  rcases hAtt0 with ⟨xStarFam, hsum0, hval⟩
  have hsum0' : xStarFam 0 + xStarFam 1 = (0 : Fin n → ℝ) := by
    simpa [Fin.sum_univ_two] using hsum0
  have hx0 : xStarFam 0 = -xStarFam 1 :=
    eq_neg_of_add_eq_zero_left hsum0'
  let xStar : Fin n → ℝ := xStarFam 1
  have hInfConv0_value :
      infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 =
        fenchelConjugate h (-xStar) + fenchelConjugate f xStar := by
    have hval' :
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 =
          fenchelConjugate h (xStarFam 0) + fenchelConjugate f (xStarFam 1) := by
      simpa [fTwo, Fin.sum_univ_two] using hval
    have hInf0 :
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 =
          infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
      simpa [hInfConvFamilyEq] using rfl
    have : fenchelConjugate h (xStarFam 0) + fenchelConjugate f (xStarFam 1) =
        fenchelConjugate h (-xStar) + fenchelConjugate f xStar := by
      simp [xStar, hx0]
    exact hInf0.trans (hval'.trans this)

  -- The exact formula and its attaining split give a dual maximizer.
  refine
    fenchel_duality_of_conjugate_add_at_zero (n := n) f g hf hg hConjSum0 ?_
  exact ⟨xStar, hInfConv0_value⟩

/-- If `f` is polyhedral and bottom-free and its effective domain meets the relative interior
of the effective domain of `-g`, the Fenchel values agree and the dual supremum is attained. -/
private lemma fenchel_duality_of_polyhedral_convex {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hfPoly : (IsPolyhedralConvexFunction n f ∧ ∀ x, f x ≠ (⊥ : EReal)))
    (hA_polyF : Set.Nonempty (effectiveDomain Set.univ f ∩
      euclideanRelativeInterior_fin n (effectiveDomain Set.univ (fun x => -g x)))) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ xStar : Fin n → ℝ,
        (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar := by
  classical
  let h : (Fin n → ℝ) → EReal := fun x => -(g x)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := hg
  rcases hfPoly with ⟨fPoly, _f_ne_bot⟩

  -- Use the family `(f, h)` with `k = 1`: index `0` is polyhedral and uses `dom`, index `1` uses `ri(dom)`.
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i => if i = 0 then f else h
  have hk : (1 : ℕ) ≤ 2 := by
    decide
  have hmPos : (0 : ℕ) < 2 := by
    decide
  have hpolyTwo :
      ∀ i : Fin 2, i.1 < 1 → IsPolyhedralConvexFunction n (fTwo i) := by
    intro i hi
    fin_cases i
    · simpa [fTwo] using fPoly
    · have : ¬ (1 < 1) := Nat.lt_irrefl 1
      exact False.elim (this hi)
  have hproperTwo :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hf
    · simpa [fTwo] using hh

  -- Qualification witness: `x0 ∈ dom f` and `x0 ∈ ri(dom g)`.
  rcases hA_polyF with ⟨x0, hx0DomF, hx0riG⟩
  have hx0riH :
      x0 ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) := by
    simpa [h] using hx0riG
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  let y0 : EuclideanSpace ℝ (Fin n) := e.symm x0
  have hPreimage_eq_image (C : Set (Fin n → ℝ)) :
      ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' C) = e.symm '' C := by
    ext y
    constructor
    · intro hy
      refine ⟨e y, hy, ?_⟩
      simp [e]
    · rintro ⟨x, hxC, rfl⟩
      simpa [e] using hxC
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
    refine ⟨y0, ?_⟩
    refine And.intro ?_ ?_
    · -- Dom-block: only index `0`, i.e. membership in `dom f`.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · have hy0 : (y0 : Fin n → ℝ) = x0 := by
          simp [y0, e]
        simpa [fTwo, hy0] using hx0DomF
      · have : ¬ (1 < 1) := Nat.lt_irrefl 1
        exact False.elim (this hi)
    · -- Ri-block: only index `1`, i.e. relative interior of `dom h`.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      fin_cases i
      · exact False.elim ((Nat.not_succ_le_zero 0) hi)
      · have hy0ri :
            y0 ∈ euclideanRelativeInterior n
              (e.symm '' effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) := by
          have := (mem_euclideanRelativeInterior_fin_iff
            (n := n)
            (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)
            (x := x0)).1 hx0riH
          simpa [y0, e] using this
        simpa [hPreimage_eq_image, fTwo] using hy0ri

  -- Apply the polyhedral-prefix conjugation formula and extract the bridge at `0` plus attainment.
  obtain ⟨hConjEq, hAttained⟩ :=
    _root_.ERealConvex.conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
      (f := fTwo) (k := 1) (hk := hk) (hmPos := hmPos) hpolyTwo hproperTwo hdomRiTwo
  have hConjEq0 :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
    simpa using congrArg (fun F => F 0) hConjEq
  have hInfConvFamilyEq :
      infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
        infimal_convolution (fenchelConjugate f) (fenchelConjugate h) := by
    have hConjTwo :
        (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
          (fun i : Fin 2 =>
            if i = 0 then fenchelConjugate f else fenchelConjugate h) := by
      funext i
      fin_cases i
      · simp [fTwo]
      · simp [fTwo]
    simpa [hConjTwo] using
      (infimal_convolution_eq_family_two
        (fenchelConjugate f) (fenchelConjugate h)).symm
  have hConjEq0' :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimal_convolution (fenchelConjugate f) (fenchelConjugate h) 0 := by
    simpa [hInfConvFamilyEq] using hConjEq0
  have hSumRewrite :
      (fun x => ∑ i : Fin 2, fTwo i x) = fun x => f x + h x := by
    funext x
    simp [fTwo, Fin.sum_univ_two]
  have hConjSum0 :
      fenchelConjugate (fun x => f x + (-(g x))) 0 =
        infimal_convolution (fenchelConjugate f) (fenchelConjugate (fun x => -(g x))) 0 := by
    simpa only [hSumRewrite, h] using hConjEq0'

  -- Attainment for the binary infimal convolution at `0`.
  have hAtt0 := hAttained (0 : Fin n → ℝ)
  rcases hAtt0 with ⟨xStarFam, hsum0, hval⟩
  have hsum0' : xStarFam 0 + xStarFam 1 = (0 : Fin n → ℝ) := by
    simpa [Fin.sum_univ_two] using hsum0
  have hx0 : xStarFam 0 = -xStarFam 1 :=
    eq_neg_of_add_eq_zero_left hsum0'
  let u : Fin n → ℝ := xStarFam 1
  have hInfConv0_value :
      infimal_convolution (fenchelConjugate f) (fenchelConjugate h) 0 =
        fenchelConjugate f (-u) + fenchelConjugate h u := by
    have hval' :
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 =
          fenchelConjugate f (xStarFam 0) + fenchelConjugate h (xStarFam 1) := by
      simpa [fTwo, Fin.sum_univ_two] using hval
    have hInf0 :
        infimal_convolution (fenchelConjugate f) (fenchelConjugate h) 0 =
          infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
      simpa [hInfConvFamilyEq] using rfl
    have : fenchelConjugate f (xStarFam 0) + fenchelConjugate h (xStarFam 1) =
        fenchelConjugate f (-u) + fenchelConjugate h u := by
      simp [u, hx0]
    exact hInf0.trans (hval'.trans this)

  refine
    fenchel_duality_of_conjugate_add_at_zero_swap (n := n) f g hf hg hConjSum0 ?_
  exact ⟨u, hInfConv0_value⟩

/-- If `f` and `-g` are polyhedral and bottom-free with intersecting effective domains,
the Fenchel values agree and the dual supremum is attained. -/
private lemma fenchel_duality_of_polyhedral_pair {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x))
    (hfPoly : (IsPolyhedralConvexFunction n f ∧ ∀ x, f x ≠ (⊥ : EReal)))
    (hgPoly : (IsPolyhedralConvexFunction n (fun x => -g x) ∧ ∀ x, -g x ≠ (⊥ : EReal)))
    (hA_pair : Set.Nonempty (effectiveDomain Set.univ f ∩ effectiveDomain Set.univ (fun x => -g x))) :
    (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
      ∃ xStar : Fin n → ℝ,
        (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar := by
  classical
  let h : (Fin n → ℝ) → EReal := fun x => -(g x)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := hg
  rcases hfPoly with ⟨fPoly, _f_ne_bot⟩
  rcases hgPoly with ⟨hPoly, _h_ne_bot⟩
  have hPoly' : IsPolyhedralConvexFunction n h := by
    simpa [h] using hPoly

  -- Use the family `(h, f)` with `k = 2`, i.e. both indices are in the dom-block.
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i => if i = 0 then h else f
  have hk : (2 : ℕ) ≤ 2 := by
    decide
  have hmPos : (0 : ℕ) < 2 := by
    decide
  have hpolyTwo :
      ∀ i : Fin 2, i.1 < 2 → IsPolyhedralConvexFunction n (fTwo i) := by
    intro i _hi
    fin_cases i
    · simpa [fTwo] using hPoly'
    · simpa [fTwo] using fPoly
  have hproperTwo :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hh
    · simpa [fTwo] using hf

  -- Qualification witness: `x0 ∈ dom f` and `x0 ∈ dom g` gives nonemptiness of the dom-block.
  rcases hA_pair with ⟨x0, hx0DomF, hx0DomG⟩
  have hx0DomH :
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) h := by
    simpa [h] using hx0DomG
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  let y0 : EuclideanSpace ℝ (Fin n) := e.symm x0
  have hdomRiTwo :
      Set.Nonempty
        ((⋂ i : {i : Fin 2 // i.1 < 2},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTwo i)))
          ∩
          (⋂ i : {i : Fin 2 // 2 ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTwo i)))) := by
    refine ⟨y0, ?_⟩
    refine And.intro ?_ ?_
    · -- Dom-block: both indices, use the two dom witnesses.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, _hi⟩
      fin_cases i
      · have hy0 : (y0 : Fin n → ℝ) = x0 := by
          simp [y0, e]
        simpa [fTwo, hy0] using hx0DomH
      · have hy0 : (y0 : Fin n → ℝ) = x0 := by
          simp [y0, e]
        simpa [fTwo, hy0] using hx0DomF
    · -- Ri-block is empty for `k = 2`; membership is trivial by contradiction.
      refine Set.mem_iInter.2 ?_
      intro i
      rcases i with ⟨i, hi⟩
      have : ¬ (2 ≤ i.1) :=
        Nat.not_le_of_gt i.2
      exact False.elim (this hi)

  obtain ⟨hConjEq, hAttained⟩ :=
    _root_.ERealConvex.conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
      (f := fTwo) (k := 2) (hk := hk) (hmPos := hmPos) hpolyTwo hproperTwo hdomRiTwo
  have hConjEq0 :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
    simpa using congrArg (fun F => F 0) hConjEq
  have hInfConvFamilyEq :
      infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) := by
    have hConjTwo :
        (fun i : Fin 2 => fenchelConjugate (fTwo i)) =
          (fun i : Fin 2 =>
            if i = 0 then fenchelConjugate h else fenchelConjugate f) := by
      funext i
      fin_cases i
      · simp [fTwo]
      · simp [fTwo]
    simpa [hConjTwo] using
      (infimal_convolution_eq_family_two
        (fenchelConjugate h) (fenchelConjugate f)).symm
  have hConjEq0' :
      fenchelConjugate (fun x => ∑ i : Fin 2, fTwo i x) 0 =
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 := by
    simpa [hInfConvFamilyEq] using hConjEq0
  have hSumRewrite :
      (fun x => ∑ i : Fin 2, fTwo i x) = fun x => h x + f x := by
    funext x
    simp [fTwo, Fin.sum_univ_two]
  have hConjSum0 :
      fenchelConjugate (fun x => f x + (-(g x))) 0 =
        infimal_convolution (fenchelConjugate (fun x => -(g x))) (fenchelConjugate f) 0 := by
    have hConjSum0_hf :
        fenchelConjugate (fun x => h x + f x) 0 =
          infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 := by
      simpa only [hSumRewrite] using hConjEq0'
    have hSwap : (fun x => f x + h x) = fun x => h x + f x := by
      funext x
      simp [add_comm]
    simpa [h, hSwap] using hConjSum0_hf

  have hAtt0 := hAttained (0 : Fin n → ℝ)
  rcases hAtt0 with ⟨xStarFam, hsum0, hval⟩
  have hsum0' : xStarFam 0 + xStarFam 1 = (0 : Fin n → ℝ) := by
    simpa [Fin.sum_univ_two] using hsum0
  have hx0 : xStarFam 0 = -xStarFam 1 :=
    eq_neg_of_add_eq_zero_left hsum0'
  let xStar : Fin n → ℝ := xStarFam 1
  have hInfConv0_value :
      infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 =
        fenchelConjugate h (-xStar) + fenchelConjugate f xStar := by
    have hval' :
        infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 =
          fenchelConjugate h (xStarFam 0) + fenchelConjugate f (xStarFam 1) := by
      simpa [fTwo, Fin.sum_univ_two] using hval
    have hInf0 :
        infimal_convolution (fenchelConjugate h) (fenchelConjugate f) 0 =
          infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fTwo i)) 0 := by
      simpa [hInfConvFamilyEq] using rfl
    have : fenchelConjugate h (xStarFam 0) + fenchelConjugate f (xStarFam 1) =
        fenchelConjugate h (-xStar) + fenchelConjugate f xStar := by
      simp [xStar, hx0]
    exact hInf0.trans (hval'.trans this)

  refine
    fenchel_duality_of_conjugate_add_at_zero (n := n) f g hf hg hConjSum0 ?_
  exact ⟨xStar, hInfConv0_value⟩

/-- For proper convex `f` and `-g`, each of three domain qualifications gives equal
Fenchel values and a dual maximizer. If `-g` is polyhedral and bottom-free, its domain
must meet the relative interior of the domain of `f`. If `f` is polyhedral and bottom-free,
its domain must meet the relative interior of the domain of `-g`. If both are polyhedral
and bottom-free, their effective domains must meet. -/
lemma fenchel_duality_dual_attained_of_polyhedral {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x)) :
    ((IsPolyhedralConvexFunction n (fun x => -g x) ∧ ∀ x, -g x ≠ (⊥ : EReal)) ∧
        Set.Nonempty (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) ∩
          effectiveDomain Set.univ (fun x => -g x)) →
        (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
          ∃ xStar : Fin n → ℝ,
            (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar) ∧
    ((IsPolyhedralConvexFunction n f ∧ ∀ x, f x ≠ (⊥ : EReal)) ∧
        Set.Nonempty (effectiveDomain Set.univ f ∩
          euclideanRelativeInterior_fin n (effectiveDomain Set.univ (fun x => -g x))) →
        (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
          ∃ xStar : Fin n → ℝ,
            (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar) ∧
    ((IsPolyhedralConvexFunction n f ∧ ∀ x, f x ≠ (⊥ : EReal)) ∧
        (IsPolyhedralConvexFunction n (fun x => -g x) ∧ ∀ x, -g x ≠ (⊥ : EReal)) ∧
        Set.Nonempty (effectiveDomain Set.univ f ∩ effectiveDomain Set.univ (fun x => -g x)) →
        (⨅ x, fenchelPrimalObjective f g x) = (⨆ p, fenchelDualObjective f g p) ∧
          ∃ xStar : Fin n → ℝ,
            (⨆ p, fenchelDualObjective f g p) = fenchelDualObjective f g xStar) := by
  -- One or both members of the pair can form the polyhedral prefix.
  refine And.intro ?_ (And.intro ?_ ?_)
  · rintro ⟨hgPoly, hA_polyG⟩
    exact
      fenchel_duality_of_polyhedral_concave (n := n) f g hf hg hgPoly hA_polyG
  · rintro ⟨hfPoly, hA_polyF⟩
    exact
      fenchel_duality_of_polyhedral_convex (n := n) f g hf hg hfPoly hA_polyF
  · rintro ⟨hfPoly, hgPoly, hA_pair⟩
    exact
      fenchel_duality_of_polyhedral_pair (n := n) f g hf hg hfPoly hgPoly hA_pair

end ERealConvex
