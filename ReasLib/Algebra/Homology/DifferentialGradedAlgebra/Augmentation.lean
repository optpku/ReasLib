/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.DegreeZero

/-!
# Augmentations of chain differential graded algebras

An augmentation to an ordinary commutative algebra retains the elementary chain-map description
and preserves multiplication in degree zero.  For a nonnegative source,
`Augmentation.toChainHom` exposes the corresponding chain-DGA homomorphism.  In arbitrary integer
degrees, the map on zeroth homology is constructed directly from the original chain map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- An augmentation of a chain DGA to an ordinary algebra in degree zero. -/
@[stacks 09PN "infrastructure: augmentation to an ordinary algebra"]
structure Augmentation (A : ChainDGAlgebra.{u, v} R)
    (S : Type v) [CommRing S] [Algebra R S] where
  /-- The underlying chain map to the single-term complex. -/
  toChainMap : A.toChainComplex ⟶ degreeZeroComplex R S
  /-- The degree-zero component preserves the unit. -/
  map_one : (degreeZeroIso R S).hom (toChainMap.f 0 A.one) = 1
  /-- The degree-zero component preserves multiplication. -/
  map_mul (x y : A.X 0) :
    (degreeZeroIso R S).hom (toChainMap.f 0 (A.mul 0 0 x y)) =
      (degreeZeroIso R S).hom (toChainMap.f 0 x) *
        (degreeZeroIso R S).hom (toChainMap.f 0 y)

namespace Augmentation

variable {A B : ChainDGAlgebra.{u, v} R}
variable {S : Type v} [CommRing S] [Algebra R S]

/-- Precomposing an augmentation with a chain-DGA homomorphism preserves the unit. -/
theorem comp_map_one (augmentation : Augmentation B S) (f : Hom A B) :
    (degreeZeroIso R S).hom
        ((f.toChainMap ≫ augmentation.toChainMap).f 0 A.one) = 1 := by
  change (degreeZeroIso R S).hom
    (augmentation.toChainMap.f 0 (f.toChainMap.f 0 A.one)) = 1
  rw [f.map_one]
  exact augmentation.map_one

/-- Precomposing an augmentation with a chain-DGA homomorphism preserves multiplication in
degree zero. -/
theorem comp_map_mul (augmentation : Augmentation B S) (f : Hom A B)
    (x y : A.X 0) :
    (degreeZeroIso R S).hom
        ((f.toChainMap ≫ augmentation.toChainMap).f 0 (A.mul 0 0 x y)) =
      (degreeZeroIso R S).hom
          ((f.toChainMap ≫ augmentation.toChainMap).f 0 x) *
        (degreeZeroIso R S).hom
          ((f.toChainMap ≫ augmentation.toChainMap).f 0 y) := by
  change (degreeZeroIso R S).hom
      (augmentation.toChainMap.f 0 (f.toChainMap.f 0 (A.mul 0 0 x y))) =
    (degreeZeroIso R S).hom (augmentation.toChainMap.f 0 (f.toChainMap.f 0 x)) *
      (degreeZeroIso R S).hom (augmentation.toChainMap.f 0 (f.toChainMap.f 0 y))
  exact (congrArg
    (fun z : B.X 0 ↦ (degreeZeroIso R S).hom (augmentation.toChainMap.f 0 z))
    (f.map_mul 0 0 x y)).trans (augmentation.map_mul _ _)

/-- Pull an augmentation back along a chain-DGA homomorphism. -/
def comp (augmentation : Augmentation B S) (f : Hom A B) : Augmentation A S where
  toChainMap := f.toChainMap ≫ augmentation.toChainMap
  map_one := augmentation.comp_map_one f
  map_mul := augmentation.comp_map_mul f

/-- The chain map of a pulled-back augmentation is the composite chain map. -/
@[simp]
theorem comp_toChainMap (augmentation : Augmentation B S) (f : Hom A B) :
    (augmentation.comp f).toChainMap =
      f.toChainMap ≫ augmentation.toChainMap := rfl

variable [A.IsStrictlyCommutative]

end Augmentation

namespace Hom

variable {A B : ChainDGAlgebra.{u, v} R}
variable [A.IsStrictlyCommutative] [B.IsStrictlyCommutative]
variable {S T : Type v} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

end Hom

namespace Augmentation

variable {A B C : ChainDGAlgebra.{u, v} R}
variable [A.IsStrictlyCommutative] [B.IsStrictlyCommutative] [C.IsStrictlyCommutative]
variable {S T U : Type v}
variable [CommRing S] [CommRing T] [CommRing U]
variable [Algebra R S] [Algebra R T] [Algebra R U]

namespace Hom

variable {augmentationA : Augmentation A S}
variable {augmentationB : Augmentation B T}
variable {augmentationC : Augmentation C U}

end Hom

end Augmentation

end ChainDGAlgebra
