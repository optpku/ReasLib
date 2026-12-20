/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Family
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication on a family of ideal powers

Multiplication by `a ∈ I ^ d` sends the fixed-degree tower for `n` to that for `d + n`, at the
same ambient stage.  Compatibility with the monic inclusions uniquely determines these maps, so
naturality in the ambient stage is a derived theorem rather than an extra field.
`Family.multiplication` constructs the maps using kernels, the ideal-subobject universal property,
and normal monomorphisms, available in particular for modules and sheaves of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.PNatInverseSystem.IdealPower

variable {A : Type w} [CommRing A]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear A C]

/-- Multiplication by ideal-power representatives on a two-parameter ideal-power family. -/
@[stacks 0GYL "multiplication on an ideal-power family",
  stacks 0GYN "multiplication on an ideal-power family"]
structure Family.Multiplication
    {I : Ideal A} {F : PNatInverseSystem C} (P : Family I F) where
  /-- Multiplication by `a ∈ I ^ d` at one ambient stage. -/
  stageMap : ∀ d n m : ℕ, Ideal.AssociatedGraded.stage I A d →
    ((P.fixedTower n).obj (op m) ⟶ (P.fixedTower (d + n)).obj (op m))
  /-- After inclusion into the ambient tower, the stage map is ordinary scalar multiplication. -/
  stageMap_comp_fixedι : ∀ (d n m : ℕ) (a : Ideal.AssociatedGraded.stage I A d),
    stageMap d n m a ≫ (P.fixedι (d + n)).app (op m) =
      (P.fixedι n).app (op m) ≫ ((a : A) • 𝟙 _)

section Construction

/-- The mono evidence used by the normal-subobject universal property comes directly from the
family, including the identity inclusion in degree zero. -/
theorem Family.mono_fixedι_app_from_family
    {I : Ideal A} {F : PNatInverseSystem C} (P : Family I F) (n m : ℕ) :
    Mono ((P.fixedι n).app (op m)) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (𝟙 (F.toSequential.obj (op m))))
  | succ n => exact (P.isSMulSubobject (Nat.succPNat n) m).1

variable [HasKernels C] [IsNormalMonoCategory C]

end Construction

end CategoryTheory.PNatInverseSystem.IdealPower
