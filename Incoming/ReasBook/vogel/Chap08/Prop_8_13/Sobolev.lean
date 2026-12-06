/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Sobolev.W11

/-!
# The Sobolev space W¹,¹ on an open Euclidean domain

The space consists of pairs of scalar and Euclidean-vector `L¹` classes satisfying
the weak-gradient integration-by-parts identity against every admissible test field.
Its projections recover the underlying function and weak gradient.
-/

open VariationalRegularization

/- vogel | Chap08.Prop_8_13 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Prop_8_13.Sobolev -/
#check (@_root_.VariationalRegularization.w11Submodule :
  ∀ {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
    Submodule ℝ
      (MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ×
        MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)))

#check (@_root_.VariationalRegularization.mem_w11Submodule_iff :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ×
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)},
    f ∈ w11Submodule Ω ↔
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing f.1 v =
          -∫ x, inner ℝ (f.2 x) (v.toTestFunction x) ∂domainMeasure Ω)

#check (@_root_.VariationalRegularization.W11 :
  ∀ {d : ℕ}, TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) → Type)

#check (@_root_.VariationalRegularization.W11.toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    W¹,¹(Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

#check (@_root_.VariationalRegularization.W11.weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    W¹,¹(Ω) → MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))

#check (@_root_.VariationalRegularization.W11.ofLp :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)),
    (∀ v : AdmissibleTestField Ω,
      admissibleDivergencePairing toL1 v =
        -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω) → W¹,¹(Ω))

#check (@_root_.VariationalRegularization.W11.ofLp_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω),
    (W11.ofLp toL1 weakGradient hPairing).toL1 = toL1)

#check (@_root_.VariationalRegularization.W11.ofLp_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω),
    (W11.ofLp toL1 weakGradient hPairing).weakGradient = weakGradient)

#check (@_root_.VariationalRegularization.W11.pairing_eq_neg_integral_inner :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) (v : AdmissibleTestField Ω),
    admissibleDivergencePairing f.toL1 v =
      -∫ x, inner ℝ (f.weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω)

#check (@_root_.VariationalRegularization.W11.ext :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f g : W¹,¹(Ω)},
    f.toL1 = g.toL1 → f.weakGradient = g.weakGradient → f = g)

#check (@_root_.VariationalRegularization.W11.zero_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ((0 : W¹,¹(Ω)).toL1) = 0)

#check (@_root_.VariationalRegularization.W11.zero_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ((0 : W¹,¹(Ω)).weakGradient) = 0)

#check (@_root_.VariationalRegularization.W11.add_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W¹,¹(Ω)),
    (f + g).toL1 = f.toL1 + g.toL1)

#check (@_root_.VariationalRegularization.W11.add_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W¹,¹(Ω)),
    (f + g).weakGradient = f.weakGradient + g.weakGradient)

#check (@_root_.VariationalRegularization.W11.neg_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)),
    (-f).toL1 = -f.toL1)

#check (@_root_.VariationalRegularization.W11.neg_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)),
    (-f).weakGradient = -f.weakGradient)

#check (@_root_.VariationalRegularization.W11.smul_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ) (f : W¹,¹(Ω)),
    (a • f).toL1 = a • f.toL1)

#check (@_root_.VariationalRegularization.W11.smul_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ) (f : W¹,¹(Ω)),
    (a • f).weakGradient = a • f.weakGradient)

#check (@_root_.VariationalRegularization.W11.sub_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W¹,¹(Ω)),
    (f - g).toL1 = f.toL1 - g.toL1)

#check (@_root_.VariationalRegularization.W11.sub_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W¹,¹(Ω)),
    (f - g).weakGradient = f.weakGradient - g.weakGradient)

#check (@_root_.VariationalRegularization.W11.nsmul_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (f : W¹,¹(Ω)),
    (n • f).toL1 = n • f.toL1)

#check (@_root_.VariationalRegularization.W11.nsmul_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (f : W¹,¹(Ω)),
    (n • f).weakGradient = n • f.weakGradient)

#check (@_root_.VariationalRegularization.W11.zsmul_toL1 :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℤ) (f : W¹,¹(Ω)),
    (n • f).toL1 = n • f.toL1)

#check (@_root_.VariationalRegularization.W11.zsmul_weakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℤ) (f : W¹,¹(Ω)),
    (n • f).weakGradient = n • f.weakGradient)

#check (@_root_.VariationalRegularization.W11.integralNormWeakGradient :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    W¹,¹(Ω) → ℝ)

#check (@_root_.VariationalRegularization.W11.integralNormWeakGradient_def :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)),
    f.integralNormWeakGradient = ∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω)
