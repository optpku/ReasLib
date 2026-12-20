/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Real inverses that fix the tails

If a real bijection fixes every point with absolute value at least
`R`, its selected inverse fixes the same points. This also applies
to strictly increasing surjections. For nonnegative `R`, the support
of the difference between the inverse and the identity is contained
in `[-R, R]`.
-/

public section

namespace Real

/-- A real bijection that fixes every point of absolute value at least `R` has a selected
inverse `Function.invFun` that fixes those same points. -/
theorem invFun_eq_self_of_abs_ge
    {f : ℝ → ℝ} {R : ℝ} (hbij : Function.Bijective f)
    (houtside : ∀ x : ℝ, R ≤ |x| → f x = x)
    {y : ℝ} (hy : R ≤ |y|) :
    Function.invFun f y = y := by
  have hinv : f (Function.invFun f y) = y :=
    Function.rightInverse_invFun hbij.2 y
  apply hbij.1
  calc
    f (Function.invFun f y) = y := hinv
    _ = f y := (houtside y hy).symm

/-- A strictly monotone surjection on the reals that fixes all points of absolute value
at least `R` has a selected inverse that fixes those same points. -/
theorem invFun_eq_self_of_strictMono_surjective_of_abs_ge
    {f : ℝ → ℝ} {R : ℝ} (hmono : StrictMono f) (hsurj : Function.Surjective f)
    (houtside : ∀ x : ℝ, R ≤ |x| → f x = x)
    {y : ℝ} (hy : R ≤ |y|) :
    Function.invFun f y = y := by
  exact invFun_eq_self_of_abs_ge ⟨hmono.injective, hsurj⟩ houtside hy

/-- For a nonnegative radius `R`, if a real bijection fixes every point of absolute value
at least `R`, the support of its selected inverse minus the identity lies in `[-R, R]`. -/
theorem support_invFun_sub_id_subset_Icc
    {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hbij : Function.Bijective f)
    (houtside : ∀ x : ℝ, R ≤ |x| → f x = x) :
    Function.support (fun y : ℝ ↦ Function.invFun f y - y) ⊆ Set.Icc (-R) R := by
  intro y hySupport
  change Function.invFun f y - y ≠ 0 at hySupport
  by_cases hyIcc : y ∈ Set.Icc (-R) R
  · exact hyIcc
  · have hyOutside : R ≤ |y| := le_of_lt (lt_of_not_ge fun h =>
      hyIcc (Set.mem_Icc.mpr (abs_le.mp h)))
    exact (hySupport (sub_eq_zero.mpr (invFun_eq_self_of_abs_ge hbij houtside hyOutside))).elim

end Real
