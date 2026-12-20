/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.FamilyContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Bounds

/-! # Continuity and compact representatives for the perturbed form -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticValue_compact_representatives
    [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin stop eta : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (gRef : SmoothRiemannianMetric I M) (K : Set M)
    (heta : 0 < eta) (hK : IsCompact K)
    (hearly : forall clock : HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Ioc origin (origin + eta) -> forall x : M,
      forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W)
    (htail : forall clock : HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Icc (origin + eta) stop -> forall x : M,
      x ∉ K -> forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W) :
    let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
      {z | z.proj ∈ K ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
    IsCompact L ∧
      (forall t, t ∈ Set.Ioc origin (origin + eta) -> forall x : M,
        forall z : HarnackCarrierFiber (E := E) (I := I) (M := M) x,
          0 < hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi t x z) ∧
      (forall t, t ∈ Set.Icc (origin + eta) stop ->
        forall z : HarnackCarrierTotal (E := E) (I := I) (M := M),
          hamiltonPerturbedHarnackQuadraticValue
              (E := E) (I := I) (M := M) S origin phi psi
                t z.proj z.2 <= 0 ->
            exists w, w ∈ L ∧
              hamiltonPerturbedHarnackQuadraticValue
                  (E := E) (I := I) (M := M) S origin phi psi
                    t w.proj w.2 <= 0 ∧
                (hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t z.proj z.2 < 0 ->
                  hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t w.proj w.2 < 0)) := by
  dsimp only
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ K ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  have hL : IsCompact L := harnackCarrierNormSq_level_isCompact
    (E := E) (I := I) (M := M) gRef hK
  refine ⟨hL, ?_, ?_⟩
  · intro t ht x z
    by_cases hz : z = 0
    · subst z
      rw [hamiltonPerturbedHarnackQuadraticValue_zero]
      norm_num
    · let clock : HarnackClock := ⟨origin, t, ht.1⟩
      rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin phi psi t ht.1 x z hz]
      exact hearly clock rfl ht x z.1 z.2 hz
  · intro t ht z hzq
    have horiginT : origin < t :=
      lt_of_lt_of_le (lt_add_of_pos_right origin heta) ht.1
    have hz : z.2 ≠ 0 := by
      intro hz0
      rw [hz0, hamiltonPerturbedHarnackQuadraticValue_zero] at hzq
      norm_num at hzq
    let clock : HarnackClock := ⟨origin, t, horiginT⟩
    have hzbase : z.proj ∈ K := by
      by_contra hzK
      have hQ : 0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi t z.proj) (psi t) z.proj z.2.1 z.2.2 :=
        htail clock rfl ht z.proj hzK z.2.1 z.2.2 hz
      have hqeq := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin phi psi
          t horiginT z.proj z.2 hz
      exact (not_lt_of_ge hzq) (hqeq.symm ▸ hQ)
    let qnorm := harnackCarrierNormSq
      (E := E) (I := I) (M := M) gRef z
    have hqnorm : 0 < qnorm :=
      harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef z hz
    let c := (Real.sqrt qnorm)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hqnorm))
    let zn := normalizeHarnackCarrier
      (E := E) (I := I) (M := M) gRef z.proj z.2
    have hzn : zn = c • z.2 := by
      simp only [zn, normalizeHarnackCarrier, ite_eq_right hz, c, qnorm]
    have hznne : zn ≠ 0 := by
      rw [hzn]
      exact smul_ne_zero hc hz
    let w : HarnackCarrierTotal (E := E) (I := I) (M := M) :=
      Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) z.proj zn
    have hwnorm : harnackCarrierNormSq
        (E := E) (I := I) (M := M) gRef w = 1 := by
      exact normalizeHarnackCarrier_normSq
        (E := E) (I := I) (M := M) gRef z.proj z.2 hz
    have hwL : w ∈ L := ⟨hzbase, hwnorm⟩
    have hqz := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin phi psi
        t horiginT z.proj z.2 hz
    have hqw := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin phi psi
        t horiginT w.proj w.2 hznne
    have hscale :
        hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
            (phi t z.proj) (psi t) z.proj zn.1 zn.2 =
          c ^ 2 * hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
            (phi t z.proj) (psi t) z.proj z.2.1 z.2.2 := by
      rw [hzn]
      exact hamiltonPerturbedHarnackQuadraticAt_smul
        (I := I) S clock (phi t z.proj) (psi t) z.proj c z.2.1 z.2.2
    have hvalue : hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t w.proj w.2 =
        c ^ 2 * hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t z.proj z.2 := by
      rw [hqw, hqz]
      exact hscale
    refine ⟨w, hwL, ?_, ?_⟩
    · rw [hvalue]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hzq
    · intro hstrict
      rw [hvalue]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hstrict

private def hamiltonCoordinateQuadratic
    {Idx : Type*} [Fintype Idx]
    {P : Type*}
    (gInv : P → Idx → Idx → Real)
    (R : P → (Fin 4 → Idx) → Real)
    (Pterm : P → (Fin 3 → Idx) → Real)
    (Mterm : P → (Fin 2 → Idx) → Real)
    (U : P → (Fin 2 → Idx) → Real)
    (W : P → (Fin 1 → Idx) → Real)
    (q : P) : Real :=
  (∑ A : Fin 4 → Idx, ∑ B : Fin 4 → Idx,
    (∏ a : Fin 4, gInv q (A a) (B a)) *
      R q (fun a => A (curvatureSlotSwap a)) *
        (U q (fun a => B (Fin.castAdd 2 a)) *
          U q (fun a => B (Fin.natAdd 2 a)))) +
  2 * (∑ A : Fin 3 → Idx, ∑ B : Fin 3 → Idx,
    (∏ a : Fin 3, gInv q (A a) (B a)) * Pterm q A *
      (U q (fun a => B (Fin.castAdd 1 a)) *
        W q (fun a => B (Fin.natAdd 2 a)))) +
  ∑ A : Fin 2 → Idx, ∑ B : Fin 2 → Idx,
    (∏ a : Fin 2, gInv q (A a) (B a)) * Mterm q A *
      (W q (fun a => B (Fin.castAdd 1 a)) *
        W q (fun a => B (Fin.natAdd 1 a)))

private theorem hamiltonCoordinateQuadratic_continuous
    {Idx : Type*} [Fintype Idx]
    {P : Type*} [TopologicalSpace P]
    (gInv : P → Idx → Idx → Real)
    (R : P → (Fin 4 → Idx) → Real)
    (Pterm : P → (Fin 3 → Idx) → Real)
    (Mterm : P → (Fin 2 → Idx) → Real)
    (U : P → (Fin 2 → Idx) → Real)
    (W : P → (Fin 1 → Idx) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (hR : ∀ slots, Continuous (fun q => R q slots))
    (hP : ∀ slots, Continuous (fun q => Pterm q slots))
    (hM : ∀ slots, Continuous (fun q => Mterm q slots))
    (hU : ∀ slots, Continuous (fun q => U q slots))
    (hW : ∀ slots, Continuous (fun q => W q slots)) :
    Continuous (hamiltonCoordinateQuadratic gInv R Pterm Mterm U W) := by
  have hInvProd {s : Nat} (A B : Fin s → Idx) : Continuous
      (fun q : P => ∏ a : Fin s, gInv q (A a) (B a)) :=
    continuous_finsetProd Finset.univ fun a _ => hgInv (A a) (B a)
  have hcurvSummand (A B : Fin 4 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 4, gInv q (A a) (B a)) *
          R q (fun a => A (curvatureSlotSwap a)) *
            (U q (fun a => B (Fin.castAdd 2 a)) *
              U q (fun a => B (Fin.natAdd 2 a)))) :=
    ((hInvProd A B).mul (hR (fun a => A (curvatureSlotSwap a)))).mul
      ((hU (fun a => B (Fin.castAdd 2 a))).mul
        (hU (fun a => B (Fin.natAdd 2 a))))
  have hpSummand (A B : Fin 3 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 3, gInv q (A a) (B a)) * Pterm q A *
          (U q (fun a => B (Fin.castAdd 1 a)) *
            W q (fun a => B (Fin.natAdd 2 a)))) :=
    ((hInvProd A B).mul (hP A)).mul
      ((hU (fun a => B (Fin.castAdd 1 a))).mul
        (hW (fun a => B (Fin.natAdd 2 a))))
  have hmSummand (A B : Fin 2 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 2, gInv q (A a) (B a)) * Mterm q A *
          (W q (fun a => B (Fin.castAdd 1 a)) *
            W q (fun a => B (Fin.natAdd 1 a)))) :=
    ((hInvProd A B).mul (hM A)).mul
      ((hW (fun a => B (Fin.castAdd 1 a))).mul
        (hW (fun a => B (Fin.natAdd 1 a))))
  unfold hamiltonCoordinateQuadratic
  exact ((continuous_finsetSum Finset.univ fun A _ =>
    continuous_finsetSum Finset.univ fun B _ => hcurvSummand A B).add
      (continuous_const.mul
        (continuous_finsetSum Finset.univ fun A _ =>
          continuous_finsetSum Finset.univ fun B _ => hpSummand A B))).add
    (continuous_finsetSum Finset.univ fun A _ =>
      continuous_finsetSum Finset.univ fun B _ => hmSummand A B)

private def tensorCoordinateNormSq
    {Idx : Type*} [Fintype Idx] {P : Type*} {s : Nat}
    (gInv : P → Idx → Idx → Real)
    (A : P → (Fin s → Idx) → Real) (q : P) : Real :=
  ∑ I0 : Fin s → Idx, ∑ J0 : Fin s → Idx,
    (∏ a : Fin s, gInv q (I0 a) (J0 a)) * A q I0 * A q J0

private theorem tensorCoordinateNormSq_continuous
    {Idx : Type*} [Fintype Idx] {P : Type*} [TopologicalSpace P]
    {s : Nat}
    (gInv : P → Idx → Idx → Real)
    (A : P → (Fin s → Idx) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (hA : ∀ slots, Continuous (fun q => A q slots)) :
    Continuous (tensorCoordinateNormSq gInv A) := by
  apply continuous_finsetSum
  intro I0 _
  apply continuous_finsetSum
  intro J0 _
  exact ((continuous_finsetProd Finset.univ fun a _ =>
    hgInv (I0 a) (J0 a)).mul (hA I0)).mul (hA J0)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.metricFamilyNormSq_sections_continuous
    [I.Boundaryless]
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular)
    {P : Type*} [TopologicalSpace P] {s : Nat}
    (time : P → {t : Real // t ∈ K}) (htime : Continuous time)
    (b : P → M) (hb : Continuous b)
    (A : (q : P) → Tensor0SSpace s I (b q))
    (hA : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel s Real E) (b q) (A q))) :
    Continuous (fun q : P => normSq0S (I := I) (G.metric (time q).1)
      (b q) s (A q)) := by
  rw [continuous_iff_continuousAt]
  intro q0
  let alpha : M := b q0
  let V : Set P := {q | b q ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hVopen : IsOpen V :=
    (chartLeviCivitaGoodSet_isOpen (I := I) alpha).preimage hb
  have hq0V : q0 ∈ V := self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)
  have hlocal : ContinuousOn
      (fun q : P => normSq0S (I := I) (G.metric (time q).1)
        (b q) s (A q)) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let Q := {q : P // q ∈ V}
    let bQ : Q → M := fun q => b q.1
    let pull : Q → {t : Real // t ∈ K} × M := fun q => (time q.1, b q.1)
    have hbQ : Continuous bQ := hb.comp continuous_subtype_val
    have hpull : Continuous pull :=
      (htime.comp continuous_subtype_val).prodMk hbQ
    have hbase (q : Q) :
        bQ q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
      chartLeviCivitaGoodSet_mem_baseSet (I := I) q.2
    have hslot (i : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' E (bQ q)
          (chartBasisVecFiber (I := I) alpha i (bQ q))) :=
      (chartBasisVec_contMDiffOn (I := I) alpha i).continuousOn.comp_continuous
        hbQ hbase
    have hinv (i j : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => chartInvGramMatrix (I := I) (G.metric (time q.1).1)
          alpha (bQ q) i j) := by
      exact chartInvGramMatrix_family_comp_continuous
        (I := I) hG hK alpha pull hpull (fun q => q.2) i j
    have hcomp (slots : Fin s → Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => A q.1
          (fun a => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))) :=
      TensorMultilinear.continuous_section_apply_base
        (𝕜 := Real) (I := I) (M := M) bQ hbQ (fun q : Q => A q.1)
        (hA.comp continuous_subtype_val)
        (fun a q => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))
        (fun a => hslot (slots a))
    let gInv : Q → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun q i j =>
      chartInvGramMatrix (I := I) (G.metric (time q.1).1) alpha (bQ q) i j
    let Acomp : Q → (Fin s → Fin (Module.finrank Real E)) → Real :=
      fun q slots => A q.1
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))
    have hsum : Continuous (tensorCoordinateNormSq gInv Acomp) :=
      tensorCoordinateNormSq_continuous gInv Acomp
        (fun i j => by simpa only [gInv] using hinv i j)
        (fun slots => by simpa only [Acomp] using hcomp slots)
    refine hsum.congr ?_
    intro q
    let basis := chartBasisFamily (I := I) alpha (hbase q)
    have hinverse : MetricInverseInBasis (I := I)
        (G.metric (time q.1).1) (bQ q) basis
        (fun i j => chartInvGramMatrix (I := I)
          (G.metric (time q.1).1) alpha (bQ q) i j) := by
      simpa only [basis] using chartInvGram_inverse
        (I := I) (G.metric (time q.1).1) alpha (hbase q)
    change tensorCoordinateNormSq gInv Acomp q =
      normSq0S (I := I) (G.metric (time q.1).1) (bQ q) s (A q.1)
    symm
    rw [normSq0S_eq_coord (I := I) (G.metric (time q.1).1)
      (bQ q) s basis _ hinverse]
    unfold coordInner0S tensorCoordinateNormSq tensor0SComponent gInv Acomp
    simp only [basis, chartBasisFamily_apply]
  exact hlocal.continuousAt (hVopen.mem_nhds hq0V)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonCoordinateQuadratic_sections_continuous
    {P : Type*} [TopologicalSpace P]
    (b : P → M) (hb : Continuous b)
    (v : Fin (Module.finrank Real E) →
      (q : P) → TangentSpace I (b q))
    (hv : ∀ i, Continuous
      (fun q : P => Bundle.TotalSpace.mk' E (b q) (v i q)))
    (gInv : P → Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (R : (q : P) → Tensor0SSpace 4 I (b q))
    (hR : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) (b q) (R q)))
    (Pterm : (q : P) → Tensor0SSpace 3 I (b q))
    (hP : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) (b q) (Pterm q)))
    (Mterm : (q : P) → Tensor0SSpace 2 I (b q))
    (hM : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q) (Mterm q)))
    (U : (q : P) → Tensor0SSpace 2 I (b q))
    (hU : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q) (U q)))
    (W : (q : P) → Tensor0SSpace 1 I (b q))
    (hW : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) (b q) (W q))) :
    Continuous
      (hamiltonCoordinateQuadratic gInv
        (fun q slots => R q (fun a => v (slots a) q))
        (fun q slots => Pterm q (fun a => v (slots a) q))
        (fun q slots => Mterm q (fun a => v (slots a) q))
        (fun q slots => U q (fun a => v (slots a) q))
        (fun q slots => W q (fun a => v (slots a) q))) := by
  have hRcomp (slots : Fin 4 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => R q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb R hR
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hPcomp (slots : Fin 3 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => Pterm q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb Pterm hP
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hMcomp (slots : Fin 2 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => Mterm q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb Mterm hM
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hUcomp (slots : Fin 2 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => U q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb U hU
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hWcomp (slots : Fin 1 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => W q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb W hW
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  exact hamiltonCoordinateQuadratic_continuous _ _ _ _ _ _ hgInv
    hRcomp hPcomp hMcomp hUcomp hWcomp

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadratic_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t) :
    Continuous
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          q.2.proj q.2.2.1 q.2.2.2) := by
  classical
  let P := {t : Real // t ∈ K} ×
    HarnackCarrierTotal (E := E) (I := I) (M := M)
  have hbaseP : Continuous (fun q : P => q.2.proj) :=
    (FiberBundle.continuous_proj (HarnackCarrierModel (E := E))
      (HarnackCarrierFiber (E := E) (I := I) (M := M))).comp continuous_snd
  have hKcarrier : K ⊆ D.carrier := fun _ ht => D.regular_subset (hK ht)
  have hrmFamily := hS.rm04Cont.mono hKcarrier
  have hpFamily := hamiltonPAt_family_continuous (I := I) S hS hK
  have hmFamily := hamiltonMAt_origin_family_continuous
    (I := I) S hS origin hK horigin
  rw [continuous_iff_continuousAt]
  intro q0
  let alpha : M := q0.2.proj
  let V : Set P :=
    {q | q.2.proj ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hVopen : IsOpen V :=
    (chartLeviCivitaGoodSet_isOpen (I := I) alpha).preimage hbaseP
  have hq0V : q0 ∈ V := by
    exact self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)
  have hlocal : ContinuousOn
      (fun q : P =>
        hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          q.2.proj q.2.2.1 q.2.2.2) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let Q := {q : P // q ∈ V}
    let b : Q → M := fun q => q.1.2.proj
    have hb : Continuous b := hbaseP.comp continuous_subtype_val
    let pull : Q → {t : Real // t ∈ K} × M :=
      fun q => (q.1.1, q.1.2.proj)
    have hpull : Continuous pull :=
      (continuous_fst.comp continuous_subtype_val).prodMk hb
    have hbase (q : Q) :
        b q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet := by
      exact chartLeviCivitaGoodSet_mem_baseSet (I := I) q.2
    have hslot (i : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' E (b q)
          (chartBasisVecFiber (I := I) alpha i (b q))) := by
      exact (chartBasisVec_contMDiffOn (I := I) alpha i).continuousOn.comp_continuous
        hb hbase
    have hrmTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) (b q)
          (S.base.rm04 q.1.1.1 (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hrmFamily
      exact hrmFamily.comp hpull
    have hpTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) (b q)
          (hamiltonPAt (I := I) (S.base.metric q.1.1.1) (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hpFamily
      change Continuous
        ((fun q : {t : Real // t ∈ K} × M =>
          Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) q.2
            (hamiltonPAt (I := I) (S.base.metric q.1.1) q.2)) ∘ pull)
      simpa only [SolutionOn.family_metric] using hpFamily.comp hpull
    have hmTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q)
          (hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
            (1 / (2 * (q.1.1.1 - origin)) : Real) •
              metricRicci (I := I) (M := M)
                (S.base.metric q.1.1.1) (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hmFamily
      change Continuous
        ((fun q : {t : Real // t ∈ K} × M =>
          Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) q.2
            (hamiltonMbarAt (I := I) (S.base.metric q.1.1) q.2 +
              (1 / (2 * (q.1.1 - origin)) : Real) •
                metricRicci (I := I) (M := M)
                  (S.base.metric q.1.1) q.2)) ∘ pull)
      simpa only [SolutionOn.family_metric] using hmFamily.comp hpull
    have huTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q)
          (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1)) := by
      exact (harnackTwoFormToTensorTotal_continuous.comp
        harnackCarrier_first_continuous).comp
          (continuous_snd.comp continuous_subtype_val)
    have hwTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) (b q)
          q.1.2.2.2) := by
      exact harnackCarrier_second_continuous.comp
        (continuous_snd.comp continuous_subtype_val)
    have hinv (i j : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q =>
          (chartInvGramMatrix (I := I) (S.base.metric q.1.1.1)
            alpha (b q)) i j) := by
      have hraw := chartInvGramMatrix_family_comp_continuous
        (I := I) (G := S.family) hS.smoothMetric hK alpha pull hpull
        (fun q => q.2) i j
      simpa only [pull, b, SolutionOn.family_metric] using hraw
    let gInv : Q → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun q i j =>
      (chartInvGramMatrix (I := I) (S.base.metric q.1.1.1)
        alpha (b q)) i j
    let Rcomp : Q → (Fin 4 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      S.base.rm04 q.1.1.1 (b q)
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Pcomp : Q → (Fin 3 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      hamiltonPAt (I := I) (S.base.metric q.1.1.1) (b q)
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Mcomp : Q → (Fin 2 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      (hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
        (1 / (2 * (q.1.1.1 - origin)) : Real) •
          metricRicci (I := I) (M := M) (S.base.metric q.1.1.1) (b q))
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Ucomp : Q → (Fin 2 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Wcomp : Q → (Fin 1 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      q.1.2.2.2 (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    have hsum : Continuous
        (hamiltonCoordinateQuadratic gInv Rcomp Pcomp Mcomp Ucomp Wcomp) :=
      hamiltonCoordinateQuadratic_sections_continuous
        (I := I) (M := M) b hb
        (fun i q => chartBasisVecFiber (I := I) alpha i (b q)) hslot
        gInv (fun i j => by simpa only [gInv] using hinv i j)
        (fun q => S.base.rm04 q.1.1.1 (b q)) hrmTotal
        (fun q => hamiltonPAt (I := I)
          (S.base.metric q.1.1.1) (b q)) hpTotal
        (fun q => hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
          (1 / (2 * (q.1.1.1 - origin)) : Real) •
            metricRicci (I := I) (M := M)
              (S.base.metric q.1.1.1) (b q)) hmTotal
        (fun q => HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1) huTotal
        (fun q => q.1.2.2.2) hwTotal
    refine hsum.congr ?_
    intro q
    have hxbase : b q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
      hbase q
    let basis := chartBasisFamily (I := I) alpha hxbase
    have hinverse : MetricInverseInBasis (I := I)
        (S.base.metric q.1.1.1) (b q) basis
        (fun i j => (chartInvGramMatrix (I := I)
          (S.base.metric q.1.1.1) alpha (b q)) i j) := by
      simpa only [basis] using chartInvGram_inverse
        (I := I) (S.base.metric q.1.1.1) alpha hxbase
    let clock : HarnackClock :=
      ⟨origin, q.1.1.1, horigin q.1.1.1 q.1.1.2⟩
    have hM :
        hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
            (1 / (2 * (q.1.1.1 - origin)) : Real) •
              metricRicci (I := I) (M := M)
                (S.base.metric q.1.1.1) (b q) =
          hamiltonMAt (I := I) clock
            (S.base.metric q.1.1.1) (b q) := by
      simp [hamiltonMAt, clock, HarnackClock.elapsed]
    symm
    change hamiltonHarnackQuadraticAt (I := I) S clock
      (b q) q.1.2.2.1 q.1.2.2.2 = _
    dsimp only [clock]
    rw [hamiltonHarnackQuadraticAt, hamiltonQuadraticAt, curvatureBlock]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 4 basis _ hinverse]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 3 basis _ hinverse]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 2 basis _ hinverse]
    rw [← hM]
    have hUprod (B : Fin 4 → Fin (Module.finrank Real E)) :
        (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1).product
            (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1)
            (fun a => basis (B a)) =
          q.1.2.2.1 (fun a => basis (B (Fin.castAdd 2 a))) *
            q.1.2.2.1 (fun a => basis (B (Fin.natAdd 2 a))) := by
      rw [Tensor0SSpace.product_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply]
      rfl
    have hPprod (B : Fin 3 → Fin (Module.finrank Real E)) :
        (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1).product
            q.1.2.2.2 (fun a => basis (B a)) =
          q.1.2.2.1 (fun a => basis (B (Fin.castAdd 1 a))) *
            q.1.2.2.2 (fun a => basis (B (Fin.natAdd 2 a))) := by
      rw [Tensor0SSpace.product_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply]
      rfl
    have hWprod (B : Fin 2 → Fin (Module.finrank Real E)) :
        q.1.2.2.2.product q.1.2.2.2 (fun a => basis (B a)) =
          q.1.2.2.2 (fun a => basis (B (Fin.castAdd 1 a))) *
            q.1.2.2.2 (fun a => basis (B (Fin.natAdd 1 a))) := by
      rw [Tensor0SSpace.product_apply]
      rfl
    unfold hamiltonCoordinateQuadratic gInv Rcomp Pcomp Mcomp Ucomp Wcomp
    unfold coordInner0S tensor0SComponent
    simp_rw [hUprod, hPprod, hWprod]
    simp only [Tensor0SSpace.domDomCongr_apply,
      HamiltonHarnackTwoForm.toTensor0S_apply, basis, chartBasisFamily_apply]
  exact hlocal.continuousAt (hVopen.mem_nhds hq0V)

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadratic_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t)
    (phi : Real → M → Real) (psi : Real → Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ K} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ K} => psi t.1)) :
    Continuous
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          (phi q.1.1 q.2.proj) (psi q.1.1)
          q.2.proj q.2.2.1 q.2.2.2) := by
  let P := {t : Real // t ∈ K} ×
    HarnackCarrierTotal (E := E) (I := I) (M := M)
  have hbase : Continuous (fun q : P => q.2.proj) :=
    (FiberBundle.continuous_proj (HarnackCarrierModel (E := E))
      (HarnackCarrierFiber (E := E) (I := I) (M := M))).comp continuous_snd
  have hpull : Continuous (fun q : P => (q.1, q.2.proj)) :=
    continuous_fst.prodMk hbase
  have hQ : Continuous
      (fun q : P => hamiltonHarnackQuadraticAt (I := I) S
        ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
        q.2.proj q.2.2.1 q.2.2.2) :=
    hamiltonHarnackQuadratic_continuous (I := I) S hS origin hK horigin
  have hW : Continuous (fun q : P =>
      normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 1 q.2.2.2) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hK
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2.proj) hbase (fun q : P => q.2.2.2)
        (harnackCarrier_second_continuous.comp continuous_snd)
  have hU : Continuous (fun q : P =>
      normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 2 q.2.2.1.toTensor0S) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hK
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2.proj) hbase
        (fun q : P => q.2.2.1.toTensor0S)
        (harnackTwoFormToTensorTotal_continuous.comp
          (harnackCarrier_first_continuous.comp continuous_snd))
  have hphiP : Continuous (fun q : P => phi q.1.1 q.2.proj) :=
    hphi.comp hpull
  have hpsiP : Continuous (fun q : P => psi q.1.1) :=
    hpsi.comp continuous_fst
  have helapsed : Continuous (fun q : P => q.1.1 - origin) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hne : ∀ q : P, q.1.1 - origin ≠ 0 := by
    intro q hzero
    have := horigin q.1.1 q.1.2
    linarith
  have hfrac : Continuous (fun q : P => phi q.1.1 q.2.proj / (q.1.1 - origin)) :=
    hphiP.div helapsed hne
  have htotal := (hQ.add (hfrac.mul hW)).add (hpsiP.mul hU)
  change Continuous (fun q : P =>
    hamiltonHarnackQuadraticAt (I := I) S
        ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
        q.2.proj q.2.2.1 q.2.2.2 +
      phi q.1.1 q.2.proj / (q.1.1 - origin) *
        normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 1 q.2.2.2 +
      psi q.1.1 * normSq0S (I := I) (S.base.metric q.1.1)
        q.2.proj 2 q.2.2.1.toTensor0S)
  exact htotal.congr fun _ => rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticValue_continuousOn_level
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t)
    (phi : Real → M → Real) (psi : Real → Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ K} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ K} => psi t.1))
    (gRef : SmoothRiemannianMetric I M) (C : Set M) :
    ContinuousOn
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticValue (E := E) (I := I) (M := M)
          S origin phi psi q.1.1 q.2.proj q.2.2)
      {q | q.2.proj ∈ C ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1} := by
  refine (hamiltonPerturbedHarnackQuadratic_continuous
    (I := I) S hS origin hK horigin phi psi hphi hpsi).continuousOn.congr ?_
  intro q hq
  have hlevel :
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1 := hq.2
  have hz : q.2.2 ≠ 0 := by
    intro hz
    have hzero : harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 0 := by
      have hsmul := harnackCarrierNormSq_smul
        (E := E) (I := I) (M := M) gRef q.2.proj 0 q.2.2
      rw [show q.2 = Bundle.TotalSpace.mk'
          (HarnackCarrierModel (E := E)) q.2.proj 0 by
        refine Bundle.TotalSpace.ext rfl ?_
        exact heq_of_eq hz]
      simpa using hsmul
    rw [hzero] at hlevel
    norm_num at hlevel
  classical
  simp only [hamiltonPerturbedHarnackQuadraticValue,
    dite_eq_left (horigin q.1.1 q.1.2)]
  rw [ite_eq_right hz]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.hamiltonBarrierPhi_continuous
    {K : Set Real} (epsilon A origin : Real) (h : M -> Real)
    (hh : Continuous h) :
    Continuous (fun q : {t : Real // t ∈ K} × M =>
      hamiltonBarrierPhi epsilon A origin h q.1.1 q.2) := by
  have htime : Continuous (fun q : {t : Real // t ∈ K} × M =>
      q.1.1 - origin) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  exact (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul htime))).mul
      (hh.comp continuous_snd)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.hamiltonBarrierPsi_continuous
    {K : Set Real} (kappa epsilon B origin : Real) :
    Continuous (fun t : {t : Real // t ∈ K} =>
      hamiltonBarrierPsi kappa epsilon B origin t.1) := by
  have htime : Continuous (fun t : {t : Real // t ∈ K} =>
      t.1 - origin) := continuous_subtype_val.sub continuous_const
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul htime))

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticValue_continuousOn_compact_level
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {T : Set Real}
    (hTD : T ⊆ D.regular) (horigin : forall t, t ∈ T -> origin < t)
    (phi : Real -> M -> Real) (psi : Real -> Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ T} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ T} => psi t.1))
    (gRef : SmoothRiemannianMetric I M) (C : Set M) :
    ContinuousOn
      (fun q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticValue (E := E) (I := I) (M := M)
          S origin phi psi q.1 q.2.proj q.2.2)
      (T ×ˢ {z : HarnackCarrierTotal (E := E) (I := I) (M := M) |
        z.proj ∈ C ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}) := by
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ C ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) //
    q ∈ T ×ˢ L}
  let pull : P -> {t : Real // t ∈ T} ×
      HarnackCarrierTotal (E := E) (I := I) (M := M) :=
    fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
  have hpull : Continuous pull := by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun q => q.2.1) |>.prodMk
        (continuous_snd.comp continuous_subtype_val)
  have hpullLevel : forall q : P,
      (pull q).2.proj ∈ C ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
          (pull q).2 = 1 := by
    intro q
    exact q.2.2
  have hcont := hamiltonPerturbedHarnackQuadraticValue_continuousOn_level
    (I := I) S hS origin hTD horigin phi psi hphi hpsi gRef C
  have hcomp := hcont.comp_continuous hpull hpullLevel
  change Continuous (fun q : P =>
    hamiltonPerturbedHarnackQuadraticValue (E := E) (I := I) (M := M)
      S origin phi psi q.1.1 q.1.2.proj q.1.2.2)
  refine hcomp.congr ?_
  intro q
  rfl

end DifferentialGeometry.PDE.RicciFlow
