/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Rademacher
public import ReasLib.Probability.Entropy.DiscreteKL
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative entropy of a sign law

A law on the two signs is determined by its mean `m`, called its
magnetization. Its masses are `(1 + m) / 2` and `(1 - m) / 2`.
The relative entropy with respect to the uniform sign law is the sum
of these masses multiplied by `log (1 + m)` and `log (1 - m)`,
respectively.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open MeasureTheory InformationTheory
open scoped BigOperators

namespace ProbabilityTheory

open RademacherSign

/-- The real KL divergence to the uniform sign law is the average of the two scalar
`klFun` values at one plus and one minus the magnetization. -/
private theorem rademacherKlDiv_toReal_eq_halfKlFunSum (ν : ProbabilityMeasure RademacherSign) :
    (klDiv (ν : Measure RademacherSign) (rademacherUniformLaw : Measure RademacherSign)).toReal =
      (1 / 2 : ℝ) * klFun (1 + rademacherMagnetization ν) +
        (1 / 2 : ℝ) * klFun (1 - rademacherMagnetization ν) := by
  have hac : (ν : Measure RademacherSign) ≪ (rademacherUniformLaw : Measure RademacherSign) := by
    by_contra h
    obtain ⟨a, ha, _⟩ := exists_singleton_mass_witness_of_not_absolutelyContinuous
      rademacherUniformLaw ν h
    have hmass := rademacherUniformLaw_singleton_toReal a
    rw [ha, ENNReal.toReal_zero] at hmass
    norm_num at hmass
  have huniv : (Finset.univ : Finset RademacherSign) = {one, negOne} := by
    ext a
    cases a <;> simp
  have hone_not_mem : one ∉ ({negOne} : Finset RademacherSign) := by simp
  obtain ⟨hone, hneg⟩ := rademacherSingletonMasses_eq_halfAffine ν
  have half_cancel (x : ℝ) : (x / 2) / (1 / 2) = x := by ring
  rw [klDiv_toReal_eq_sum_klFun_of_absolutelyContinuous rademacherUniformLaw ν hac, huniv,
    Finset.sum_insert hone_not_mem, Finset.sum_singleton]
  simp only [ENNReal.toReal_div, rademacherUniformLaw_singleton_toReal, hone, hneg, half_cancel]

/-- The relative entropy of a probability law on `{-1,1}` with respect to the uniform law is
`((1 + m) / 2) log (1 + m) + ((1 - m) / 2) log (1 - m)`, where `m` is its magnetization. -/
theorem klDiv_toReal_rademacherUniformLaw (ν : ProbabilityMeasure RademacherSign) :
    (klDiv (ν : Measure RademacherSign) (rademacherUniformLaw : Measure RademacherSign)).toReal =
      ((1 + rademacherMagnetization ν) / 2) * Real.log (1 + rademacherMagnetization ν) +
        ((1 - rademacherMagnetization ν) / 2) * Real.log (1 - rademacherMagnetization ν) := by
  rw [rademacherKlDiv_toReal_eq_halfKlFunSum, klFun_apply, klFun_apply]
  ring

end ProbabilityTheory
