/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Principal localizations of residue-field fibers

This leaf owns the compatibility between taking a residue-field fiber and
localizing the target ring at one element.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace Ideal.Fiber

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical right `S`-algebra structure on the residue-field fiber
`p.ResidueField ⊗[R] S`. -/
noncomputable instance rightAlgebra (p : Ideal R) [p.IsPrime] : Algebra S (p.Fiber S) :=
  Algebra.TensorProduct.rightAlgebra

namespace LocalizationAway

variable (p : Ideal R) [p.IsPrime] (g : S)

/-- The structural `R`- and `S`-algebras on a principal localization form the canonical scalar
tower. -/
instance targetScalarTower : IsScalarTower R S (Localization.Away g) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The tensor product used in the localization comparison carries the canonical right action of
the unlocalized fiber. -/
noncomputable instance tensorRightAlgebra :
    Algebra (p.Fiber S) (Localization.Away g ⊗[S] p.Fiber S) :=
  Algebra.TensorProduct.rightAlgebra

/-- Commuting the two tensor factors rewrites scalar extension as localization tensored on the
left. -/
noncomputable def commute :
    p.Fiber S ⊗[S] Localization.Away g ≃ₐ[p.Fiber S]
      Localization.Away g ⊗[S] p.Fiber S :=
  Algebra.TensorProduct.commRight S (p.Fiber S) (Localization.Away g)

/-- Tensoring a principal localization with the fiber gives localization of the fiber at the
image of the same element. -/
noncomputable def tensorRight :
    Localization.Away g ⊗[S] p.Fiber S ≃ₐ[p.Fiber S]
      Localization.Away ((Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) g) :=
  IsLocalization.Away.tensorRightEquiv (p.Fiber S) g (Localization.Away g)

end LocalizationAway

section InstanceChecks

variable (p : Ideal R) [p.IsPrime] (g : S)

#guard_msgs(drop info) in
#synth Algebra S (p.Fiber S)
#guard_msgs(drop info) in
#synth IsScalarTower R S (p.Fiber S)
#guard_msgs(drop info) in
#synth IsScalarTower R S (Localization.Away g)
#guard_msgs(drop info) in
#synth Algebra (p.Fiber S) (Localization.Away g ⊗[S] p.Fiber S)

end InstanceChecks

end Ideal.Fiber
