/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Sum
public import ReasLib.Analysis.Convex.Conjugate.AdjointImage
public import ReasLib.Analysis.Convex.FunctionClosure.PolyhedralSum
public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.Convex.Polyhedral.Function
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.Function.MixedDomain
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Analysis.Convex.IntrinsicInterior.Coordinates
import ReasLib.Analysis.Convex.Polyhedral.AffineSubspace
import ReasLib.Analysis.Convex.Polyhedral.Epigraph
import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
import ReasLib.Analysis.Convex.Polyhedral.Function.Sum
import ReasLib.Analysis.Convex.Polyhedral.Function.Conjugate
import ReasLib.Analysis.Convex.Polyhedral.Function.InfimalConvolution
import ReasLib.Analysis.Convex.BlockSum
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Data.EReal.IndependentSum
import ReasLib.Data.EReal.Supremum
import ReasLib.Data.Fin.Split
import Mathlib.Tactic.FinCases

/-!
# Fenchel conjugates of sums with polyhedral summands

For a nonempty finite family of proper convex functions, the conjugate of
the sum is the infimal convolution of the conjugates when the effective
domains of the polyhedral summands and the relative interiors of the other
domains have a common point. Every dual vector then admits an attaining
decomposition. The corresponding qualification on conjugate domains
ensures that the infimal convolution of the original closed proper convex
functions is closed, proper, convex, and attained everywhere.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

open scoped BigOperators Matrix

namespace ERealConvex

open EuclideanSpace

/-- For a nonempty finite family of proper polyhedral convex functions with a common
effective-domain point, the conjugate of the sum equals the infimal convolution
of the conjugates. Every dual vector has an attaining decomposition. -/
theorem conjugate_sum_eq_infConv_attained_of_polyhedral
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hmPos : 0 < m)
    (hpoly : ∀ i : Fin m, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom : (⋂ i : Fin m, effectiveDomain Set.univ (f i)).Nonempty) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ∧
      ∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  apply conjugate_sum_eq_infConv_attained_of_prefix_full f (k := m) rfl hmPos
    (fun i _ => hpoly i) hproper
  obtain ⟨x, hx⟩ := hdom
  refine ⟨(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), ?_, ?_⟩
  · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hx i.1
  · exact Set.mem_iInter.mpr fun i => (Nat.not_le_of_gt i.1.isLt i.2).elim

/-- If a finite sum splits into two blocks with an exact binary conjugate formula,
and every attaining binary decomposition lifts to the full index set, the full
infimal convolution equals the conjugate of the sum and attains its value at
each dual vector. -/
private lemma conjugate_sum_eq_infConv_of_binary_split
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (p q : (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hsumSplit : (fun x => ∑ i, f i x) = (fun x => p x + q x))
    (hbinaryEq :
      fenchelConjugate (fun x => p x + q x) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q))
    (hbinaryAtt :
      ∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = ⊤ ∨
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y)
    (hbinaryWitnessLift :
      ∀ {xStar y : Fin n → ℝ},
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
          fenchelConjugate p (xStar - y) + fenchelConjugate q y →
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i)) :
    fenchelConjugate (fun x => ∑ i, f i x) =
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ∧
      ∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
  have hsumConjEqBinary :
      fenchelConjugate (fun x => ∑ i, f i x) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := by
    calc
      fenchelConjugate (fun x => ∑ i, f i x) =
          fenchelConjugate (fun x => p x + q x) := by
            rw [hsumSplit]
      _ = infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := hbinaryEq
  have hbinaryLeFull :
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q) ≤
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) := by
    intro xStar
    unfold infimalConvolutionFamily
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨xStarFamily, hsumFamily, rfl⟩
    have hsumConjLe :
        fenchelConjugate (fun x => ∑ i, f i x) xStar ≤
          ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
      unfold fenchelConjugate
      refine sSup_le ?_
      rintro _ ⟨x, rfl⟩
      have hdot :
          x ⬝ᵥ xStar = ∑ i, x ⬝ᵥ xStarFamily i := by
        calc
          x ⬝ᵥ xStar = x ⬝ᵥ (∑ i, xStarFamily i) := by simpa [hsumFamily]
          _ = ∑ i, x ⬝ᵥ xStarFamily i := by
                simpa using
                  (dotProduct_sum (u := x) (s := (Finset.univ : Finset (Fin m)))
                    (v := fun i : Fin m => xStarFamily i))
      have hcoeDot :
          (((x ⬝ᵥ xStar : ℝ) : EReal)) =
            ∑ i, (((x ⬝ᵥ xStarFamily i : ℝ) : EReal)) := by
        calc
          (((x ⬝ᵥ xStar : ℝ) : EReal)) = (((∑ i, x ⬝ᵥ xStarFamily i : ℝ) : EReal)) := by
            simp [hdot]
          _ = ∑ i, (((x ⬝ᵥ xStarFamily i : ℝ) : EReal)) := by
            exact
              ereal_coe_sum (s := Finset.univ)
                (φ := fun i : Fin m => x ⬝ᵥ xStarFamily i)
      have hbot_i : ∀ i : Fin m, f i x ≠ (⊥ : EReal) := by
        intro i
        exact (hproper i).2.2 x (by simp)
      have hneg :
          -(∑ i, f i x) = ∑ i, -(f i x) := by
        exact
          EReal.neg_finset_sum (s := (Finset.univ : Finset (Fin m)))
            (b := fun i : Fin m => f i x) (fun i _ => hbot_i i)
      have hsumDot :
          (((x ⬝ᵥ xStar : ℝ) : EReal) - ∑ i, f i x) =
            ∑ i, ((((x ⬝ᵥ xStarFamily i : ℝ) : EReal) - f i x)) := by
        calc
          (((x ⬝ᵥ xStar : ℝ) : EReal) - ∑ i, f i x) =
              (((x ⬝ᵥ xStar : ℝ) : EReal)) + -(∑ i, f i x) := by
                simp [sub_eq_add_neg]
          _ = (∑ i, (((x ⬝ᵥ xStarFamily i : ℝ) : EReal))) + -(∑ i, f i x) := by
                simp [hcoeDot]
          _ = (∑ i, (((x ⬝ᵥ xStarFamily i : ℝ) : EReal))) + ∑ i, -(f i x) := by
                simp [hneg]
          _ = ∑ i, ((((x ⬝ᵥ xStarFamily i : ℝ) : EReal)) + -(f i x)) := by
                rw [← Finset.sum_add_distrib]
          _ = ∑ i, ((((x ⬝ᵥ xStarFamily i : ℝ) : EReal) - f i x)) := by
                simp [sub_eq_add_neg]
      have hbound_each :
          ∀ i : Fin m,
            (((x ⬝ᵥ xStarFamily i : ℝ) : EReal) - f i x) ≤
              fenchelConjugate (f i) (xStarFamily i) := by
        intro i
        unfold fenchelConjugate
        exact le_sSup ⟨x, rfl⟩
      have hbound_sum :
          ∑ i, ((((x ⬝ᵥ xStarFamily i : ℝ) : EReal) - f i x)) ≤
            ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hbound_each i
      calc
        (((x ⬝ᵥ xStar : ℝ) : EReal) - ∑ i, f i x) =
            ∑ i, ((((x ⬝ᵥ xStarFamily i : ℝ) : EReal) - f i x)) := hsumDot
        _ ≤ ∑ i, fenchelConjugate (f i) (xStarFamily i) := hbound_sum
    have hsumConjLe' :
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
          ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
      simpa [hsumConjEqBinary] using hsumConjLe
    exact hsumConjLe'
  have hfullLeBinary :
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) ≤
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := by
    intro xStar
    rcases hbinaryAtt xStar with htop | ⟨y, hy⟩
    · rcases infimal_convolution.exists_minimizer_of_eq_top
          (f := fenchelConjugate p) (g := fenchelConjugate q) (x := xStar)
          htop with
          ⟨y, hy⟩
      rcases hbinaryWitnessLift hy with ⟨xStarFamily, hsumFamily, hvalueFamily⟩
      unfold infimalConvolutionFamily
      refine le_trans (sInf_le ⟨xStarFamily, hsumFamily, rfl⟩) ?_
      exact hvalueFamily.symm.le
    · rcases hbinaryWitnessLift hy with ⟨xStarFamily, hsumFamily, hvalueFamily⟩
      unfold infimalConvolutionFamily
      refine le_trans (sInf_le ⟨xStarFamily, hsumFamily, rfl⟩) ?_
      exact hvalueFamily.symm.le
  have hfullEqBinary' :
      infimalConvolutionFamily (fun i => fenchelConjugate (f i)) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := by
    funext xStar
    exact le_antisymm (hfullLeBinary xStar) (hbinaryLeFull xStar)
  refine ⟨?_, ?_⟩
  · calc
      fenchelConjugate (fun x => ∑ i, f i x) =
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := hsumConjEqBinary
      _ = infimalConvolutionFamily (fun i => fenchelConjugate (f i)) := hfullEqBinary'.symm
  · intro xStar
    rcases hbinaryAtt xStar with htop | ⟨y, hy⟩
    · rcases infimal_convolution.exists_minimizer_of_eq_top
          (f := fenchelConjugate p) (g := fenchelConjugate q) (x := xStar)
          htop with
          ⟨y, hy⟩
      rcases hbinaryWitnessLift hy with ⟨xStarFamily, hsumFamily, hvalueFamily⟩
      refine ⟨xStarFamily, hsumFamily, ?_⟩
      calc
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar := by
              simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hfullEqBinary'
        _ = ∑ i, fenchelConjugate (f i) (xStarFamily i) := hvalueFamily
    · rcases hbinaryWitnessLift hy with ⟨xStarFamily, hsumFamily, hvalueFamily⟩
      refine ⟨xStarFamily, hsumFamily, ?_⟩
      calc
        infimalConvolutionFamily (fun i => fenchelConjugate (f i)) xStar =
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar := by
              simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hfullEqBinary'
        _ = ∑ i, fenchelConjugate (f i) (xStarFamily i) := hvalueFamily

set_option maxHeartbeats 800000 in
/-- For proper convex functions `p` and `q`, if `p` is polyhedral and its effective
domain meets the relative interior of the effective domain of `q`, the conjugate of
`p + q` is the infimal convolution of their conjugates. At each dual vector the
convolution is `⊤` or has an attaining split.

When the two relative interiors do not meet, restrict `p` by the indicator of the
affine span of the effective domain of `q`. The all-polyhedral formula computes
the conjugate of the restricted function, and the common-relative-interior formula
allows its indicator term to be absorbed into the conjugate of `q`. -/
theorem conjugate_add_eq_infConv_of_polyhedral_left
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
    (fenchelConjugate (fun x => p x + q x) =
      infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = (⊤ : EReal) ∨
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y) := by
  classical
  by_cases hriInter :
      Set.Nonempty
        (euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))
  · exact ERealConvex.conjugate_add_eq_infConv_of_common_ri p q hproperP hproperQ hriInter
  · rcases hnonemptyDomInterRi with ⟨x0E, hx0Ppre, hx0QriPre⟩
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
      EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
    let x0 : Fin n → ℝ := e x0E
    let Qdom : Set (Fin n → ℝ) :=
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) q
    let QdomE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' Qdom
    have hQdomE :
        QdomE =
          ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' Qdom) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [e, Qdom]
      · intro hy
        refine ⟨(y : Fin n → ℝ), ?_, ?_⟩
        · simpa [Qdom] using hy
        · simp [e]
    have hx0P : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p := by
      exact hx0Ppre
    have hx0Qri_intrE :
        e.symm x0 ∈ intrinsicInterior ℝ QdomE := by
      have hx0QriE :
          e.symm x0 ∈ euclideanRelativeInterior n QdomE := by
        simpa [x0, e, hQdomE, Qdom, Set.mem_preimage] using hx0QriPre
      simpa [euclideanRelativeInterior_eq_intrinsicInterior n QdomE] using hx0QriE
    have hx0Q : x0 ∈ Qdom := by
      have hx0QmemE : e.symm x0 ∈ QdomE := intrinsicInterior_subset hx0Qri_intrE
      rcases hx0QmemE with ⟨z, hz, hzx⟩
      have hzEq : z = x0 := e.symm.injective hzx
      simpa [hzEq] using hz
    have hriQdomE :
        intrinsicInterior ℝ QdomE = e.symm '' intrinsicInterior ℝ Qdom := by
      simpa [QdomE] using
        (ContinuousLinearEquiv.image_intrinsicInterior (e := e.symm) (s := Qdom))
    have hx0Qri :
        x0 ∈ intrinsicInterior ℝ Qdom := by
      have hx0Img :
          e.symm x0 ∈ e.symm '' intrinsicInterior ℝ Qdom := by
        simpa [hriQdomE] using hx0Qri_intrE
      rcases hx0Img with ⟨z, hz, hzx⟩
      have hzEq : z = x0 := e.symm.injective hzx
      simpa [hzEq] using hz
    let M : AffineSubspace ℝ (Fin n → ℝ) :=
      affineSpan ℝ Qdom
    let indM : (Fin n → ℝ) → EReal := extendedIndicator (M : Set (Fin n → ℝ))
    let h : (Fin n → ℝ) → EReal := fun x => indM x + p x
    have hx0M : x0 ∈ (M : Set (Fin n → ℝ)) := by
      exact subset_affineSpan (k := ℝ) (s := Qdom) hx0Q
    have hdomQsubsetM :
        Qdom ⊆ (M : Set (Fin n → ℝ)) := by
      intro x hx
      exact subset_affineSpan (k := ℝ) (s := Qdom) hx
    have hMpolySet : IsPolyhedralConvexSet n (M : Set (Fin n → ℝ)) := by
      simpa [M] using
        isPolyhedralConvexSet_affineSpan
          (n := n) Qdom
    have hpolyIndM : IsPolyhedralConvexFunction n indM := by
      simpa [indM] using
        hMpolySet.extendedIndicator
    have hproperIndM :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) indM := by
      have hMconv : Convex ℝ (M : Set (Fin n → ℝ)) := AffineSubspace.convex (Q := M)
      have hMne : ((M : Set (Fin n → ℝ))).Nonempty := by
        exact ⟨x0, hx0M⟩
      simpa only [indM] using
        (properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hMconv hMne)
    have hindM_add_q_eq_q :
        (fun x => indM x + q x) = q := by
      funext x
      by_cases hxM : x ∈ (M : Set (Fin n → ℝ))
      · simp [indM, hxM]
      · have hxQtop : q x = (⊤ : EReal) := by
          by_contra hxQtop
          have hxDomQ : x ∈ Qdom := by
            have hxlt : q x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hxQtop
            simpa [Qdom, effectiveDomain_eq] using
              (show x ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ q y < (⊤ : EReal)} from
                ⟨by simp, hxlt⟩)
          exact hxM (hdomQsubsetM hxDomQ)
        simp [indM, hxM, hxQtop]
    have hsumHQ_eq :
        (fun x => h x + q x) = (fun x => p x + q x) := by
      funext x
      by_cases hxM : x ∈ (M : Set (Fin n → ℝ))
      · calc
          h x + q x = (((0 : EReal) + p x) + q x) := by
            have hind : indM x = (0 : EReal) := by simp [indM, hxM]
            simp [h, hind, add_assoc]
          _ = p x + q x := by simp
      · have hxQtop : q x = (⊤ : EReal) := by
          by_contra hxQtop
          have hxDomQ : x ∈ Qdom := by
            have hxlt : q x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hxQtop
            simpa [Qdom, effectiveDomain_eq] using
              (show x ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ q y < (⊤ : EReal)} from
                ⟨by simp, hxlt⟩)
          exact hxM (hdomQsubsetM hxDomQ)
        have hhTop : h x = (⊤ : EReal) := by
          have hpbot : p x ≠ (⊥ : EReal) := hproperP.2.2 x (by simp)
          have hind : indM x = (⊤ : EReal) := by simp [indM, hxM]
          simpa [h, hind] using (EReal.top_add_of_ne_bot (x := p x) hpbot)
        have hqbot : q x ≠ (⊥ : EReal) := hproperQ.2.2 x (by simp)
        have hpbot : p x ≠ (⊥ : EReal) := hproperP.2.2 x (by simp)
        calc
          h x + q x = (⊤ : EReal) + q x := by rw [hhTop]
          _ = (⊤ : EReal) := by
                simpa [hxQtop] using (EReal.top_add_of_ne_bot (x := q x) hqbot)
          _ = p x + q x := by
                simpa [hxQtop] using (EReal.add_top_of_ne_bot (x := p x) hpbot).symm
    let fH : Fin 2 → (Fin n → ℝ) → EReal := fun i => Fin.cases indM (fun _ => p) i
    have hfH0 : fH 0 = indM := by
      funext x
      change Fin.cases indM (fun _ => p) (⟨0, by decide⟩ : Fin 2) x = indM x
      rfl
    have hfH1 : fH 1 = p := by
      funext x
      change Fin.cases indM (fun _ => p) (⟨1, by decide⟩ : Fin 2) x = p x
      rfl
    have hpolyH : ∀ i : Fin 2, IsPolyhedralConvexFunction n (fH i) := by
      intro i
      fin_cases i
      · exact hpolyIndM
      · exact hpolyP
    have hproperHFamily :
        ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fH i) := by
      intro i
      fin_cases i
      · exact hproperIndM
      · exact hproperP
    have hdomHFamily :
        Set.Nonempty
          (⋂ i : Fin 2, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fH i)) := by
      refine ⟨x0, Set.mem_iInter.2 ?_⟩
      intro i
      fin_cases i
      · simpa [fH, indM, effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator, Set.mem_preimage] using hx0M
      · exact hx0P
    obtain ⟨hHstarEqFamily, hHstarAttFamily⟩ :=
      conjugate_sum_eq_infConv_attained_of_polyhedral fH (by decide)
        hpolyH hproperHFamily hdomHFamily
    have hHstarAtt :
        ∀ zStar : Fin n → ℝ,
          ∃ u y1 : Fin n → ℝ,
            u + y1 = zStar ∧
              fenchelConjugate h zStar =
                fenchelConjugate indM u + fenchelConjugate p y1 := by
      intro zStar
      obtain ⟨xStarFamily, hsum, hval⟩ := hHstarAttFamily zStar
      refine ⟨xStarFamily 0, xStarFamily 1, ?_, ?_⟩
      · simpa [Fin.sum_univ_two] using hsum
      · calc
          fenchelConjugate h zStar =
              fenchelConjugate (fun x => ∑ i : Fin 2, fH i x) zStar := by
                have hsumH : h = fun x => ∑ i : Fin 2, fH i x := by
                  funext x
                  rw [Fin.sum_univ_two, hfH0, hfH1]
                rw [hsumH]
          _ = infimalConvolutionFamily (fun i : Fin 2 => fenchelConjugate (fH i)) zStar := by
                exact congrArg (fun g : (Fin n → ℝ) → EReal => g zStar) hHstarEqFamily
          _ = ∑ i : Fin 2, fenchelConjugate (fH i) (xStarFamily i) := by
                simpa using hval
          _ = fenchelConjugate indM (xStarFamily 0) +
                fenchelConjugate p (xStarFamily 1) := by
                rw [Fin.sum_univ_two]
                change fenchelConjugate indM (xStarFamily 0) +
                    fenchelConjugate (fH 1) (xStarFamily 1) =
                  fenchelConjugate indM (xStarFamily 0) +
                    fenchelConjugate p (xStarFamily 1)
                rw [hfH1]
    have hproperH :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
      have hsumExists :
          ∃ x : Fin n → ℝ, (∑ i : Fin 2, fH i x) ≠ (⊤ : EReal) := by
        refine ⟨x0, ?_⟩
        have hx0PnotTop :
            p x0 ≠ (⊤ : EReal) :=
          mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := p) hx0P
        simpa [Fin.sum_univ_two, hfH0, hfH1, indM, hx0M] using hx0PnotTop
      simpa only [h, Fin.sum_univ_two, hfH0, hfH1] using
        (properConvexFunctionOn_sum_of_exists_ne_top (f := fH) hproperHFamily hsumExists)
    have hdomH_eq :
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) h =
          (M : Set (Fin n → ℝ)) ∩ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p := by
      ext x
      constructor
      · intro hx
        have hhNotTop :
            h x ≠ (⊤ : EReal) :=
          mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := h) hx
        have hxM : x ∈ (M : Set (Fin n → ℝ)) := by
          by_contra hxM
          have hhTop : h x = (⊤ : EReal) := by
            have hpbot : p x ≠ (⊥ : EReal) := hproperP.2.2 x (by simp)
            have hind : indM x = (⊤ : EReal) := by simp [indM, hxM]
            simpa [h, hind] using (EReal.top_add_of_ne_bot (x := p x) hpbot)
          exact hhNotTop hhTop
        have hxP : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p := by
          have hpNotTop : p x ≠ (⊤ : EReal) := by
            intro hpTop
            have hhTop : h x = (⊤ : EReal) := by
              have hind : indM x = (0 : EReal) := by simp [indM, hxM]
              show indM x + p x = (⊤ : EReal)
              rw [hind, zero_add, hpTop]
            exact hhNotTop hhTop
          have hplt : p x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hpNotTop
          simpa [effectiveDomain_eq] using
            (show x ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ p y < (⊤ : EReal)} from
              ⟨by simp, hplt⟩)
        exact ⟨hxM, hxP⟩
      · rintro ⟨hxM, hxP⟩
        have hpNotTop :
            p x ≠ (⊤ : EReal) :=
          mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := p) hxP
        have hhNotTop : h x ≠ (⊤ : EReal) := by
          have hind : indM x = (0 : EReal) := by simp [indM, hxM]
          have hhEq : h x = p x := by
            show indM x + p x = p x
            rw [hind, zero_add]
          rw [hhEq]
          exact hpNotTop
        have hhlt : h x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hhNotTop
        simpa [effectiveDomain_eq] using
          (show x ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ h y < (⊤ : EReal)} from
            ⟨by simp, hhlt⟩)
    have hriInterHQ :
        Set.Nonempty
          (euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)
            ∩
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                Qdom)) := by
      let C : Set (Fin n → ℝ) := (M : Set (Fin n → ℝ)) ∩ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p
      let CE : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' C
      have hCE :
          intrinsicInterior ℝ CE = e.symm '' intrinsicInterior ℝ C := by
        simpa [CE] using
          (ContinuousLinearEquiv.image_intrinsicInterior (e := e.symm) (s := C))
      have hCE_pre :
          CE =
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' C) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          simpa [e]
        · intro hy
          refine ⟨(y : Fin n → ℝ), ?_, ?_⟩
          · simpa using hy
          · simp [e]
      have hCconv : Convex ℝ C := by
        exact (AffineSubspace.convex (Q := M)).inter
          (effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := p) hproperP.1)
      obtain ⟨U, hUopen, hUeq⟩ :=
        exists_isOpen_intrinsicInterior_eq_inter_affineSpan ℝ Qdom
      have hx0U : x0 ∈ U := by
        have hx0riQ' :
            x0 ∈ U ∩ (affineSpan ℝ Qdom : Set (Fin n → ℝ)) := by
          simpa [M, ← hUeq] using hx0Qri
        exact hx0riQ'.1
      have hx0C : x0 ∈ C := ⟨hx0M, hx0P⟩
      have hx0clI : x0 ∈ closure (intrinsicInterior ℝ C) := by
        rw [hCconv.closure_intrinsicInterior]
        exact subset_closure hx0C
      have hUI : (U ∩ intrinsicInterior ℝ C).Nonempty := by
        exact
          (mem_closure_iff_nhds.1 hx0clI) U
            (IsOpen.mem_nhds hUopen hx0U)
      rcases hUI with ⟨y, hyU, hyriC⟩
      have hyC : y ∈ C := intrinsicInterior_subset hyriC
      have hyQri :
          y ∈ intrinsicInterior ℝ Qdom := by
        have hyUM :
            y ∈ U ∩ (affineSpan ℝ Qdom : Set (Fin n → ℝ)) := by
          exact ⟨hyU, by simpa [M] using hyC.1⟩
        simpa [← hUeq] using hyUM
      have hyriCE :
          e.symm y ∈ intrinsicInterior ℝ CE := by
        have hyImg : e.symm y ∈ e.symm '' intrinsicInterior ℝ C := by
          exact ⟨y, hyriC, by simp [e]⟩
        simpa [hCE] using hyImg
      have hyriQdomE :
          e.symm y ∈ intrinsicInterior ℝ QdomE := by
        have hyImg : e.symm y ∈ e.symm '' intrinsicInterior ℝ Qdom := by
          exact ⟨y, hyQri, by simp [e]⟩
        simpa [hriQdomE] using hyImg
      have hyriCE' :
          e.symm y ∈ euclideanRelativeInterior n CE := by
        simpa [euclideanRelativeInterior_eq_intrinsicInterior n CE] using hyriCE
      have hyriQdomE' :
          e.symm y ∈ euclideanRelativeInterior n QdomE := by
        simpa [euclideanRelativeInterior_eq_intrinsicInterior n QdomE] using hyriQdomE
      refine ⟨e.symm y, ?_, ?_⟩
      · simpa [Set.mem_preimage, hdomH_eq, C, CE, hCE_pre] using hyriCE'
      · simpa [Set.mem_preimage, Qdom, QdomE, hQdomE] using hyriQdomE'
    have hHQBridge :
        (fenchelConjugate (fun x => h x + q x) =
          infimal_convolution (fenchelConjugate h) (fenchelConjugate q)) ∧
        (∀ xStar : Fin n → ℝ,
          infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar = (⊤ : EReal) ∨
            ∃ y : Fin n → ℝ,
              infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar =
                fenchelConjugate h (xStar - y) + fenchelConjugate q y) := by
      exact ERealConvex.conjugate_add_eq_infConv_of_common_ri h q hproperH hproperQ hriInterHQ
    have hriInterIndQ :
        Set.Nonempty
          (euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) indM)
            ∩
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                Qdom)) := by
      refine ⟨x0E, ?_, ?_⟩
      · have hx0MEri :
            x0E ∈ euclideanRelativeInterior n
              (((M.map e.symm.toAffineMap : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
                Set (EuclideanSpace ℝ (Fin n)))) := by
          have hx0ME :
              x0E ∈
                ((M.map e.symm.toAffineMap : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
                  Set (EuclideanSpace ℝ (Fin n))) := by
            have hx0Map :
                e.symm x0 ∈
                  ((M.map e.symm.toAffineMap :
                    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
                    Set (EuclideanSpace ℝ (Fin n))) := by
              exact
                (AffineSubspace.mem_map_iff_mem_of_injective
                  (f := e.symm.toAffineMap) (x := x0) (s := M)
                  (hf := e.symm.injective)).2 hx0M
            simpa [x0, e] using hx0Map
          rw [euclideanRelativeInterior_affineSubspace_eq]
          exact hx0ME
        have hMapEq :
            ((fun a : Fin n → ℝ => e.symm a) '' (M : Set (Fin n → ℝ))) =
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' (M : Set (Fin n → ℝ))) := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            simpa [e]
          · intro hy
            refine ⟨(y : Fin n → ℝ), ?_, ?_⟩
            · simpa using hy
            · simp [e]
        simpa [indM, effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator, Set.mem_preimage, hMapEq] using hx0MEri
      · simpa [Qdom] using hx0QriPre
    have hIndQEq :
        fenchelConjugate q =
          infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) := by
      calc
        fenchelConjugate q =
            fenchelConjugate (fun x => indM x + q x) := by
              simpa [hindM_add_q_eq_q]
        _ =
            infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) := by
              exact (ERealConvex.conjugate_add_eq_infConv_of_common_ri
                  indM q hproperIndM hproperQ hriInterIndQ).1
    have hnonemptyDomInterRi' :
        Set.Nonempty
          (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
            ∩
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) q)) := by
      exact ⟨x0E, hx0Ppre, hx0QriPre⟩
    have hforwardLe :
        fenchelConjugate (fun x => p x + q x) ≤
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) := by
      exact ERealConvex.conjugate_add_le_infConv_of_polyhedral_left p q
          hpolyP hproperP hproperQ hnonemptyDomInterRi'
    have hIndQCandidate :
        ∀ y y2 : Fin n → ℝ,
          infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 ≤
            fenchelConjugate indM (y2 - y) + fenchelConjugate q y := by
      intro y y2
      rw [show infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 = _ from
        infimal_convolution_eq_sInf_add _ _ _]
      refine sInf_le ?_
      refine ⟨y2 - y, y, ?_, rfl⟩
      ext i
      simp
    have hInfCandidate :
        ∀ xStar y2 : Fin n → ℝ,
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
            fenchelConjugate p (xStar - y2) + fenchelConjugate q y2 := by
      intro xStar y2
      rw [show infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = _ from
        infimal_convolution_eq_sInf_add _ _ _]
      refine sInf_le ?_
      refine ⟨xStar - y2, y2, ?_, rfl⟩
      ext i
      simp
    have hswapAdd :
        ∀ a b c : EReal, a + (b + c) = b + a + c := by
      intro a b c
      rw [← add_assoc, add_comm a b]
    have hreverseLe :
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) ≤
          fenchelConjugate (fun x => p x + q x) := by
      intro xStar
      rcases hHQBridge.2 xStar with htop | ⟨y, hyInf⟩
      · rcases infimal_convolution.exists_minimizer_of_eq_top
            (f := fenchelConjugate h) (g := fenchelConjugate q) (x := xStar)
            htop with
            ⟨y, hy⟩
        have hyEq :
            fenchelConjugate (fun x => p x + q x) xStar =
              fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
          calc
            fenchelConjugate (fun x => p x + q x) xStar =
                fenchelConjugate (fun x => h x + q x) xStar := by
                  rw [hsumHQ_eq]
            _ = infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hHQBridge.1
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := hy
        rcases hHstarAtt (xStar - y) with ⟨u, y1, huSum, huVal⟩
        let y2 : Fin n → ℝ := u + y
        have hy2sub : y2 - y = u := by
          ext i
          simp [y2]
        have hy1split : xStar - y2 = y1 := by
          ext i
          have hcoord := congrArg (fun v : Fin n → ℝ => v i) huSum
          simp [y2] at hcoord ⊢
          linarith
        have hqLe :
            fenchelConjugate q y2 ≤
              fenchelConjugate indM u + fenchelConjugate q y := by
          calc
            fenchelConjugate q y2 =
                infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g y2) hIndQEq
            _ ≤ fenchelConjugate indM (y2 - y) + fenchelConjugate q y := by
                  exact hIndQCandidate y y2
            _ = fenchelConjugate indM u + fenchelConjugate q y := by
                  simp [hy2sub]
        have hCandidateLe :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              fenchelConjugate (fun x => p x + q x) xStar := by
          calc
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
                fenchelConjugate p y1 +
                  (fenchelConjugate indM u + fenchelConjugate q y) := by
                    gcongr
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
                  rw [huVal]
                  simpa using
                    hswapAdd (fenchelConjugate p y1)
                      (fenchelConjugate indM u) (fenchelConjugate q y)
            _ = fenchelConjugate (fun x => p x + q x) xStar := hyEq.symm
        have hInfLe :
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
              fenchelConjugate p y1 + fenchelConjugate q y2 := by
          simpa [hy1split] using (hInfCandidate xStar y2)
        exact le_trans hInfLe hCandidateLe
      · have hyEq :
            fenchelConjugate (fun x => p x + q x) xStar =
              fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
          calc
            fenchelConjugate (fun x => p x + q x) xStar =
                fenchelConjugate (fun x => h x + q x) xStar := by
                  rw [hsumHQ_eq]
            _ = infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hHQBridge.1
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := hyInf
        rcases hHstarAtt (xStar - y) with ⟨u, y1, huSum, huVal⟩
        let y2 : Fin n → ℝ := u + y
        have hy2sub : y2 - y = u := by
          ext i
          simp [y2]
        have hy1split : xStar - y2 = y1 := by
          ext i
          have hcoord := congrArg (fun v : Fin n → ℝ => v i) huSum
          simp [y2] at hcoord ⊢
          linarith
        have hqLe :
            fenchelConjugate q y2 ≤
              fenchelConjugate indM u + fenchelConjugate q y := by
          calc
            fenchelConjugate q y2 =
                infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g y2) hIndQEq
            _ ≤ fenchelConjugate indM (y2 - y) + fenchelConjugate q y := by
                  exact hIndQCandidate y y2
            _ = fenchelConjugate indM u + fenchelConjugate q y := by
                  simp [hy2sub]
        have hCandidateLe :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              fenchelConjugate (fun x => p x + q x) xStar := by
          calc
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
                fenchelConjugate p y1 +
                  (fenchelConjugate indM u + fenchelConjugate q y) := by
                    gcongr
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
                  rw [huVal]
                  simpa using
                    hswapAdd (fenchelConjugate p y1)
                      (fenchelConjugate indM u) (fenchelConjugate q y)
            _ = fenchelConjugate (fun x => p x + q x) xStar := hyEq.symm
        have hInfLe :
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
              fenchelConjugate p y1 + fenchelConjugate q y2 := by
          simpa [hy1split] using (hInfCandidate xStar y2)
        exact le_trans hInfLe hCandidateLe
    have hUniversal :
        ∀ xStar : Fin n → ℝ,
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y := by
      intro xStar
      rcases hHQBridge.2 xStar with htop | ⟨y, hyInf⟩
      · rcases infimal_convolution.exists_minimizer_of_eq_top
            (f := fenchelConjugate h) (g := fenchelConjugate q) (x := xStar)
            htop with
            ⟨y, hy⟩
        have hyEq :
            fenchelConjugate (fun x => p x + q x) xStar =
              fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
          calc
            fenchelConjugate (fun x => p x + q x) xStar =
                fenchelConjugate (fun x => h x + q x) xStar := by
                  rw [hsumHQ_eq]
            _ = infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hHQBridge.1
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := hy
        rcases hHstarAtt (xStar - y) with ⟨u, y1, huSum, huVal⟩
        let y2 : Fin n → ℝ := u + y
        have hy2sub : y2 - y = u := by
          ext i
          simp [y2]
        have hy1split : xStar - y2 = y1 := by
          ext i
          have hcoord := congrArg (fun v : Fin n → ℝ => v i) huSum
          simp [y2] at hcoord ⊢
          linarith
        have hqLe :
            fenchelConjugate q y2 ≤
              fenchelConjugate indM u + fenchelConjugate q y := by
          calc
            fenchelConjugate q y2 =
                infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g y2) hIndQEq
            _ ≤ fenchelConjugate indM (y2 - y) + fenchelConjugate q y := by
                  exact hIndQCandidate y y2
            _ = fenchelConjugate indM u + fenchelConjugate q y := by
                  simp [hy2sub]
        have hCandidateLe :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              fenchelConjugate (fun x => p x + q x) xStar := by
          calc
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
                fenchelConjugate p y1 +
                  (fenchelConjugate indM u + fenchelConjugate q y) := by
                    gcongr
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
                  rw [huVal]
                  simpa using
                    hswapAdd (fenchelConjugate p y1)
                      (fenchelConjugate indM u) (fenchelConjugate q y)
            _ = fenchelConjugate (fun x => p x + q x) xStar := hyEq.symm
        have hInfLe :
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
              fenchelConjugate p y1 + fenchelConjugate q y2 := by
          simpa [hy1split] using (hInfCandidate xStar y2)
        have hCandidateLeInf :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar := by
          exact le_trans hCandidateLe (hforwardLe xStar)
        refine ⟨y2, ?_⟩
        calc
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p y1 + fenchelConjugate q y2 :=
                le_antisymm hInfLe hCandidateLeInf
          _ = fenchelConjugate p (xStar - y2) + fenchelConjugate q y2 := by
                rw [← hy1split]
      · rcases hHstarAtt (xStar - y) with ⟨u, y1, huSum, huVal⟩
        let y2 : Fin n → ℝ := u + y
        have hy2sub : y2 - y = u := by
          ext i
          simp [y2]
        have hy1split : xStar - y2 = y1 := by
          ext i
          have hcoord := congrArg (fun v : Fin n → ℝ => v i) huSum
          simp [y2] at hcoord ⊢
          linarith
        have hyEq :
            fenchelConjugate (fun x => p x + q x) xStar =
              fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
          calc
            fenchelConjugate (fun x => p x + q x) xStar =
                fenchelConjugate (fun x => h x + q x) xStar := by
                  rw [hsumHQ_eq]
            _ = infimal_convolution (fenchelConjugate h) (fenchelConjugate q) xStar := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g xStar) hHQBridge.1
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := hyInf
        have hqLe :
            fenchelConjugate q y2 ≤
              fenchelConjugate indM u + fenchelConjugate q y := by
          calc
            fenchelConjugate q y2 =
                infimal_convolution (fenchelConjugate indM) (fenchelConjugate q) y2 := by
                  exact congrArg (fun g : (Fin n → ℝ) → EReal => g y2) hIndQEq
            _ ≤ fenchelConjugate indM (y2 - y) + fenchelConjugate q y := by
                  exact hIndQCandidate y y2
            _ = fenchelConjugate indM u + fenchelConjugate q y := by
                  simp [hy2sub]
        have hCandidateLe :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              fenchelConjugate (fun x => p x + q x) xStar := by
          calc
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
                fenchelConjugate p y1 +
                  (fenchelConjugate indM u + fenchelConjugate q y) := by
                    gcongr
            _ = fenchelConjugate h (xStar - y) + fenchelConjugate q y := by
                  rw [huVal]
                  simpa using
                    hswapAdd (fenchelConjugate p y1)
                      (fenchelConjugate indM u) (fenchelConjugate q y)
            _ = fenchelConjugate (fun x => p x + q x) xStar := hyEq.symm
        have hInfLe :
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≤
              fenchelConjugate p y1 + fenchelConjugate q y2 := by
          simpa [hy1split] using (hInfCandidate xStar y2)
        have hCandidateLeInf :
            fenchelConjugate p y1 + fenchelConjugate q y2 ≤
              infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar := by
          exact le_trans hCandidateLe (hforwardLe xStar)
        refine ⟨y2, ?_⟩
        calc
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p y1 + fenchelConjugate q y2 :=
                le_antisymm hInfLe hCandidateLeInf
          _ = fenchelConjugate p (xStar - y2) + fenchelConjugate q y2 := by
                rw [← hy1split]
    have hreverseNeTop :
        (infimal_convolution (fenchelConjugate p) (fenchelConjugate q) ≤
          fenchelConjugate (fun x => p x + q x))
        ∧
        (∀ xStar : Fin n → ℝ,
          infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar ≠ (⊤ : EReal) →
            ∃ y : Fin n → ℝ,
              infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
                fenchelConjugate p (xStar - y) + fenchelConjugate q y) := by
      refine ⟨hreverseLe, ?_⟩
      intro xStar _hneTop
      exact hUniversal xStar
    exact
      (conjugate_add_eq_top_or_split_iff_reverse_le_ne_top_split p q hforwardLe).2
        hreverseNeTop

/-- For proper convex `g` and `f`, with `g` polyhedral and its effective domain meeting
the relative interior of that of `f`, the conjugate of `g + f` at a dual point where
it differs from `⊤` is attained by a split into the two individual conjugates. -/
lemma exists_conjugate_add_split_of_polyhedral_left {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hg_poly : IsPolyhedralConvexFunction n g)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hMixedWitness :
      Set.Nonempty
        ((((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
          ∩
          euclideanRelativeInterior n
            (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))))
    (xStar : Fin n → ℝ)
    (hFinite : fenchelConjugate (fun x => g x + f x) xStar ≠ (⊤ : EReal)) :
    ∃ y : Fin n → ℝ,
      fenchelConjugate (fun x => g x + f x) xStar =
        fenchelConjugate g (xStar - y) + fenchelConjugate f y := by
  let hBridge :=
    conjugate_add_eq_infConv_of_polyhedral_left g f hg_poly hg hf hMixedWitness
  -- First rewrite the infimal convolution equality at the chosen dual point.
  have hEqAt :
      fenchelConjugate (fun x => g x + f x) xStar =
        infimal_convolution (fenchelConjugate g) (fenchelConjugate f) xStar := by
    simpa using congrArg (fun h : (Fin n → ℝ) → EReal => h xStar) hBridge.1
  -- The premise rules out the `⊤` branch, leaving only an attained decomposition.
  rcases hBridge.2 xStar with hTop | ⟨y, hy⟩
  · exact False.elim (hFinite (hEqAt.trans hTop))
  · exact ⟨y, hEqAt.trans hy⟩

/-- For a nonempty polyhedral prefix and a nonempty tail, binary exactness for the
two filtered sums and attainment within each block give the exact conjugate
sum formula and an attaining decomposition over the full index set. -/
private lemma conjugate_sum_eq_infConv_attained_of_split_prefix
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hk : k ≤ m)
    (hmPos : 0 < m)
    (hkPos : 0 < k)
    (hklt : k < m)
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
  classical
  let p : (Fin n → ℝ) → EReal :=
    fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x
  let q : (Fin n → ℝ) → EReal :=
    fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x
  have hsumSplit : (fun x => ∑ i, f i x) = (fun x => p x + q x) := by
    funext x
    have hfilterTailEq :
        Finset.univ.filter (fun i : Fin m => ¬ i.1 < k) =
          Finset.univ.filter (fun i : Fin m => k ≤ i.1) := by
      ext i
      simp [Nat.not_lt]
    calc
      ∑ i : Fin m, f i x =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), f i x) := by
            simpa using
              (Finset.sum_filter_add_sum_filter_not
                (s := (Finset.univ : Finset (Fin m)))
                (p := fun i : Fin m => i.1 < k)
                (f := fun i : Fin m => f i x)).symm
      _ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) := by
            rw [hfilterTailEq]
      _ = p x + q x := by
            simp [p, q]
  have htwoBlockData :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q ∧
      (∃ x0 : Fin n → ℝ,
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p ∧
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm x0 ∈
            euclideanRelativeInterior n
              ((fun a : Fin n → ℝ => WithLp.toLp 2 a) ''
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) := by
    simpa [p, q] using
      ERealConvex.proper_filtered_sums_and_dom_ri
        (f := f) (hproper := hproper) (hdom_ri := hdom_ri)
  have hproperP :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p := htwoBlockData.1
  have hproperQ :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q := htwoBlockData.2.1
  have hdomRiWitnessBlock :
      ∃ x0 : Fin n → ℝ,
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) p ∧
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm x0 ∈
            euclideanRelativeInterior n
              ((fun a : Fin n → ℝ => WithLp.toLp 2 a) ''
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) q)) :=
    htwoBlockData.2.2
  have hnonemptyDomInterRi :
      Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q)) :=
    (EuclideanSpace.nonempty_inter_relativeInterior_iff
      (effectiveDomain Set.univ p) (effectiveDomain Set.univ q)).mpr hdomRiWitnessBlock
  rcases hdom_ri with ⟨x0E, hx0E⟩
  have hdomHead :
      Set.Nonempty
        (⋂ i : {i : Fin m // i.1 < k},
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1)) := by
    refine ⟨(x0E : Fin n → ℝ), Set.mem_iInter.2 ?_⟩
    intro i
    have hLeft :
        x0E ∈
          ⋂ j : {j : Fin m // j.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j)) :=
      hx0E.1
    have hxPre :
        x0E ∈
          ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1)) := by
      simpa using (Set.mem_iInter.mp hLeft) i
    simpa [Set.mem_preimage] using hxPre
  have hriTail :
      Set.Nonempty
        (⋂ i : {i : Fin m // k ≤ i.1},
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1))) := by
    refine ⟨x0E, Set.mem_iInter.2 ?_⟩
    intro i
    have hRight :
        x0E ∈
          ⋂ j : {j : Fin m // k ≤ j.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f j)) :=
      hx0E.2
    simpa using (Set.mem_iInter.mp hRight) i
  have hpolyMem :
      ∀ i : Fin m, i ∈ ({i : Fin m | i.1 < k} : Set (Fin m)) →
        IsPolyhedralConvexFunction n (f i) := by
    intro i hi
    exact hpoly i hi
  have hdomIpoly :
      Set.Nonempty
        (⋂ i : {i : Fin m // i ∈ ({i : Fin m | i.1 < k} : Set (Fin m))},
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i.1)) := by
    simpa using hdomHead
  let i0 : Fin m := ⟨0, hmPos⟩
  have hi0 : i0 ∈ ({i : Fin m | i.1 < k} : Set (Fin m)) := by
    simpa [i0] using hkPos
  have hIpolyNonempty : ({i : Fin m | i.1 < k} : Set (Fin m)) ≠ ∅ := by
    exact Set.nonempty_iff_ne_empty.mp ⟨i0, hi0⟩
  have hpolyP :
      IsPolyhedralConvexFunction n p := by
    simpa [p] using
      IsPolyhedralConvexFunction.sum_filter_of_common_domain
        (f := f) (Ipoly := ({i : Fin m | i.1 < k} : Set (Fin m))) (hpolyMem := hpolyMem)
        (hproper := hproper) (hdom := hdomIpoly)
        (hIpolyNonempty := hIpolyNonempty)
  have hbinaryBridge :
      (fenchelConjugate (fun x => p x + q x) =
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q)) ∧
      (∀ xStar : Fin n → ℝ,
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar = ⊤ ∨
          ∃ y : Fin n → ℝ,
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              fenchelConjugate p (xStar - y) + fenchelConjugate q y) :=
    conjugate_add_eq_infConv_of_polyhedral_left
      (p := p) (q := q) hpolyP hproperP hproperQ hnonemptyDomInterRi
  have hheadBlockAttained :
      ∀ xHead : Fin n → ℝ,
        ∃ headFamily : {i : Fin m // i.1 < k} → Fin n → ℝ,
          (∑ i, headFamily i) = xHead ∧
            fenchelConjugate p xHead =
              ∑ i : {i : Fin m // i.1 < k},
                fenchelConjugate (f i.1) (headFamily i) := by
    intro xHead
    let J : Type := {i : Fin m // i.1 < k}
    let fJ : J → (Fin n → ℝ) → EReal := fun j => f j.1
    let kHead : ℕ := Fintype.card J
    let eJ : J ≃ Fin kHead := Fintype.equivFin J
    let fFin : Fin kHead → (Fin n → ℝ) → EReal := fun i => fJ (eJ.symm i)
    have hpolyFin : ∀ i : Fin kHead, IsPolyhedralConvexFunction n (fFin i) := by
      intro i
      simpa [fFin, fJ] using hpoly (eJ.symm i).1 (eJ.symm i).2
    have hproperFin :
        ∀ i : Fin kHead, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fFin i) := by
      intro i
      simpa [fFin, fJ] using hproper (eJ.symm i).1
    have hdomFin :
        Set.Nonempty
          (⋂ i : Fin kHead, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fFin i)) := by
      rcases hdomHead with ⟨x0, hx0⟩
      refine ⟨x0, Set.mem_iInter.2 ?_⟩
      intro i
      simpa [fFin, fJ] using (Set.mem_iInter.mp hx0) (eJ.symm i)
    have hJnonempty : Nonempty J := by
      refine ⟨⟨⟨0, hmPos⟩, ?_⟩⟩
      simpa using hkPos
    have hkHeadPos : 0 < kHead := by
      simpa [kHead] using (Fintype.card_pos_iff.mpr hJnonempty)
    obtain ⟨hconjEqFin, hattainFin⟩ :=
      conjugate_sum_eq_infConv_attained_of_polyhedral fFin hkHeadPos hpolyFin hproperFin hdomFin
    have hsumFinToJ :
        (fun x => ∑ i : Fin kHead, fFin i x) = (fun x => ∑ j : J, fJ j x) := by
      funext x
      have hsumEq :=
        Fintype.sum_equiv eJ
          (fun j : J => fJ j x)
          (fun i : Fin kHead => fJ (eJ.symm i) x)
          (by intro j; simp)
      simpa [fFin] using hsumEq.symm
    have hsumJToFilter :
        (fun x => ∑ j : J, fJ j x) =
          (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) := by
      funext x
      simpa [J, fJ] using
        (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m => i.1 < k)
          (f := fun i : Fin m => f i x))
    have hsumFinToFilter :
        (fun x => ∑ i : Fin kHead, fFin i x) =
          (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) :=
      hsumFinToJ.trans hsumJToFilter
    obtain ⟨xHeadFin, hsumHeadFin, hvalHeadFin⟩ := hattainFin xHead
    let headFamily : J → Fin n → ℝ := fun j => xHeadFin (eJ j)
    have hsumHeadJ : (∑ j : J, headFamily j) = xHead := by
      calc
        (∑ j : J, headFamily j) =
            ∑ i : Fin kHead, headFamily (eJ.symm i) := by
              simpa [headFamily] using
                (Fintype.sum_equiv eJ
                  (fun j : J => headFamily j)
                  (fun i : Fin kHead => headFamily (eJ.symm i))
                  (by intro j; simp [headFamily]))
        _ = ∑ i : Fin kHead, xHeadFin i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [headFamily]
        _ = xHead := hsumHeadFin
    have hsumConjJEqFin :
        (∑ j : J, fenchelConjugate (f j.1) (headFamily j)) =
          ∑ i : Fin kHead, fenchelConjugate (fFin i) (xHeadFin i) := by
      calc
        (∑ j : J, fenchelConjugate (f j.1) (headFamily j)) =
            ∑ i : Fin kHead, fenchelConjugate (f (eJ.symm i).1) (headFamily (eJ.symm i)) := by
              simpa using
                (Fintype.sum_equiv eJ
                  (fun j : J => fenchelConjugate (f j.1) (headFamily j))
                  (fun i : Fin kHead =>
                    fenchelConjugate (f (eJ.symm i).1) (headFamily (eJ.symm i)))
                  (by intro j; simp))
        _ = ∑ i : Fin kHead, fenchelConjugate (fFin i) (xHeadFin i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [fFin, fJ, headFamily]
    refine ⟨headFamily, hsumHeadJ, ?_⟩
    have hconjHeadFin :
        fenchelConjugate (fun x => ∑ i : Fin kHead, fFin i x) xHead =
          ∑ i : Fin kHead, fenchelConjugate (fFin i) (xHeadFin i) := by
      calc
        fenchelConjugate (fun x => ∑ i : Fin kHead, fFin i x) xHead =
            infimalConvolutionFamily (fun i : Fin kHead => fenchelConjugate (fFin i)) xHead := by
              simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g xHead) hconjEqFin
        _ = ∑ i : Fin kHead, fenchelConjugate (fFin i) (xHeadFin i) := hvalHeadFin
    calc
      fenchelConjugate
          (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) xHead =
        fenchelConjugate (fun x => ∑ i : Fin kHead, fFin i x) xHead := by
          rw [hsumFinToFilter]
      _ = ∑ i : Fin kHead, fenchelConjugate (fFin i) (xHeadFin i) := hconjHeadFin
      _ = ∑ i : J, fenchelConjugate (f i.1) (headFamily i) := hsumConjJEqFin.symm
  have htailBlockAttained :
      ∀ xTail : Fin n → ℝ,
        ∃ tailFamily : {i : Fin m // k ≤ i.1} → Fin n → ℝ,
          (∑ i, tailFamily i) = xTail ∧
            fenchelConjugate q xTail =
              ∑ i : {i : Fin m // k ≤ i.1},
                fenchelConjugate (f i.1) (tailFamily i) := by
    intro xTail
    simpa [q] using
      ERealConvex.conjugate_tail_sum_attained
        (f := f) (hklt := hklt) hproper hriTail xTail
  have hbinaryWitnessLift :
      ∀ {xStar y : Fin n → ℝ},
        infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
          fenchelConjugate p (xStar - y) + fenchelConjugate q y →
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimal_convolution (fenchelConjugate p) (fenchelConjugate q) xStar =
              ∑ i, fenchelConjugate (f i) (xStarFamily i) := by
    intro xStar y hbinaryValue
    exact ERealConvex.exists_full_split_of_block_attainment f p q
      hheadBlockAttained htailBlockAttained hbinaryValue
  exact
    conjugate_sum_eq_infConv_of_binary_split
      (f := f) (p := p) (q := q) (hproper := hproper)
      hsumSplit hbinaryBridge.1 hbinaryBridge.2 hbinaryWitnessLift

/-- Let `f` be a nonempty finite family of proper convex functions on `ℝⁿ` whose
first `k` members are polyhedral. If their effective domains meet the relative
interiors of the remaining effective domains at a common point, the conjugate
of the sum equals the infimal convolution of the conjugates. Every dual vector
has an attaining decomposition, including where the value is `⊤`. -/
theorem conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hk : k ≤ m)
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
  by_cases hk0 : k = 0
  · exact
      ERealConvex.conjugate_sum_eq_infConv_attained_of_prefix_zero
        (f := f) (hk0 := hk0) (hmPos := hmPos)
        (hproper := hproper) (hdom_ri := hdom_ri)
  · have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hkm : k = m
    · exact
        ERealConvex.conjugate_sum_eq_infConv_attained_of_prefix_full
          (f := f) (hkm := hkm) (hmPos := hmPos)
          (hpoly := hpoly) (hproper := hproper) (hdom_ri := hdom_ri)
    · have hklt : k < m := lt_of_le_of_ne hk hkm
      exact
        conjugate_sum_eq_infConv_attained_of_split_prefix
          (f := f) (hk := hk) (hmPos := hmPos) (hkPos := hkPos) (hklt := hklt)
          (hpoly := hpoly) (hproper := hproper) (hdom_ri := hdom_ri)

/-- The infimal convolution of a nonempty finite family of closed proper convex
functions with a polyhedral prefix of length `k` is closed proper convex and attained
at every point if the effective domains of the first `k` conjugates and the relative
interiors of the remaining conjugates' effective domains have a common point. -/
theorem infConv_family_closedProper_attained_of_mixed_domains
    {n m k : ℕ} (hk : k ≤ m) (f : Fin m → (Fin n → ℝ) → EReal)
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hpoly : ∀ i : Fin m, i.1 < k → IsPolyhedralConvexFunction n (f i))
    (hdomStar_riStar :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))))))
    (hmPos : 0 < m) :
    ERealFunction.ClosedConvexFunction (infimalConvolutionFamily f) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (infimalConvolutionFamily f) ∧
      ∀ x : Fin n → ℝ,
        ∃ xFamily : Fin m → Fin n → ℝ,
          (∑ i, xFamily i) = x ∧
            infimalConvolutionFamily f x = ∑ i, f i (xFamily i) := by
  have hpolyConj : ∀ i : Fin m, i.1 < k → IsPolyhedralConvexFunction n (fenchelConjugate (f i)) := by
    intro i hi
    exact (polyhedralConvexFunction_fenchelConjugate n (f i)) (hpoly i hi)
  have hproperConj :
      ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i)) := by
    intro i
    simpa using (proper_fenchelConjugate_of_proper (n := n) (f := f i) (hproper i))
  have hdomConj :
      Set.Nonempty
        (⋂ i : Fin m,
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))) := by
    rcases hdomStar_riStar with ⟨x0E, hx0E⟩
    refine ⟨(x0E : Fin n → ℝ), Set.mem_iInter.2 ?_⟩
    intro i
    by_cases hi : i.1 < k
    · have hLeft :
          x0E ∈
            ⋂ j : {j : Fin m // j.1 < k},
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f j))) :=
        hx0E.1
      have hxPre :
          x0E ∈
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))) := by
        simpa using (Set.mem_iInter.mp hLeft) ⟨i, hi⟩
      simpa [Set.mem_preimage] using hxPre
    · have hkLe : k ≤ i.1 := Nat.le_of_not_gt hi
      have hRight :
          x0E ∈
            ⋂ j : {j : Fin m // k ≤ j.1},
              euclideanRelativeInterior n
                ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f j))) :=
        hx0E.2
      have hxri :
          x0E ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))) := by
        simpa using (Set.mem_iInter.mp hRight) ⟨i, hkLe⟩
      have hxPre :
          x0E ∈
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))) :=
        (euclideanRelativeInterior_subset_closure n
          (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate (f i))))).1 hxri
      simpa [Set.mem_preimage] using hxPre
  have hproperSumConj :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x => ∑ i, fenchelConjugate (f i) x) := by
    obtain ⟨x, hx⟩ := hdomConj
    exact properConvexFunctionOn_sum_of_exists_ne_top hproperConj
      ⟨x, EReal.finset_sum_ne_top _ _ fun i _ =>
        mem_effectiveDomain_imp_ne_top (Set.mem_iInter.mp hx i)⟩
  have hthm :
      fenchelConjugate (fun x => ∑ i, fenchelConjugate (f i) x) =
        infimalConvolutionFamily (fun i => fenchelConjugate (fenchelConjugate (f i))) ∧
      ∀ x : Fin n → ℝ,
        ∃ xFamily : Fin m → Fin n → ℝ,
          (∑ i, xFamily i) = x ∧
            infimalConvolutionFamily (fun i => fenchelConjugate (fenchelConjugate (f i))) x =
              ∑ i, fenchelConjugate (fenchelConjugate (f i)) (xFamily i) := by
    simpa using
      (conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
        (f := fun i => fenchelConjugate (f i)) (hk := hk) (hmPos := hmPos)
        (hpoly := hpolyConj) (hproper := hproperConj) (hdom_ri := hdomStar_riStar))
  have hbiconj :
      ∀ i : Fin m, fenchelConjugate (fenchelConjugate (f i)) = f i := by
    intro i
    exact fenchelConjugate_biconjugate_eq_of_closedConvex n (f i)
      (hclosed i).2 (hclosed i).1 (fun x => (hproper i).2.2 x (Set.mem_univ x))
  have hEqInf :
      fenchelConjugate (fun x => ∑ i, fenchelConjugate (f i) x) =
        infimalConvolutionFamily f := by
    calc
      fenchelConjugate (fun x => ∑ i, fenchelConjugate (f i) x) =
          infimalConvolutionFamily (fun i => fenchelConjugate (fenchelConjugate (f i))) :=
        hthm.1
      _ = infimalConvolutionFamily f := by
        simp [hbiconj]
  have hclosedInf : ERealFunction.ClosedConvexFunction (infimalConvolutionFamily f) := by
    have hclosedConjSum :
        ERealFunction.ClosedConvexFunction (fenchelConjugate (fun x => ∑ i, fenchelConjugate (f i) x)) :=
      ⟨(fenchelConjugate_closedConvex (n := n) (f := fun x => ∑ i, fenchelConjugate (f i) x)).2,
        (fenchelConjugate_closedConvex (n := n) (f := fun x => ∑ i, fenchelConjugate (f i) x)).1⟩
    simpa [hEqInf] using hclosedConjSum
  have hproperInf :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (infimalConvolutionFamily f) := by
    have hproperConjSumConj :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
          (fenchelConjugate (fun x => ∑ i, fenchelConjugate (f i) x)) :=
      proper_fenchelConjugate_of_proper (n := n) (f := fun x => ∑ i, fenchelConjugate (f i) x)
        hproperSumConj
    simpa [hEqInf] using hproperConjSumConj
  refine ⟨hclosedInf, hproperInf, ?_⟩
  intro x
  rcases hthm.2 x with ⟨xFamily, hsum, hval⟩
  refine ⟨xFamily, hsum, ?_⟩
  simpa [hbiconj] using hval

end ERealConvex
