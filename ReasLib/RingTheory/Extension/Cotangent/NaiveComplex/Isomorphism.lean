/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex

/-!
# Isomorphisms of naive cotangent complexes

Mutually inverse morphisms of algebra extensions induce an explicit isomorphism of their naive
cotangent complexes.  This file centralizes the chain-map composition argument.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace Algebra.Extension.NaiveCotangent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {P Q : Algebra.Extension.{w} R S}

/-- The kernel-surjection of an extension makes scalar multiplication compatible across the
tensor factors defining its conormal module. -/
@[stacks 07BN "extension cotangent tensor compatibility"]
instance cotangentCompatibleSMul (P : Algebra.Extension.{w} R S) :
    _root_.TensorProduct.CompatibleSMul P.Ring S S P.Cotangent :=
  _root_.TensorProduct.CompatibleSMul.of_algebraMap_surjective
    S P.Cotangent P.algebraMap_surjective

/-- Scalar extension of the kernel cotangent module is canonically the lifted conormal module
used in the naive cotangent complex. -/
@[stacks 07BN "scalar-extended kernel cotangent identification"]
noncomputable def cotangentBaseChangeIso (P : Algebra.Extension.{w} R S) :
    ModuleCat.of.{max v w} S (TensorProduct P.Ring S P.ker.Cotangent) ≅
      ModuleCat.of.{max v w} S (Lift P) :=
  ((P.cotangentEquivCotangentKer.symm.baseChange P.Ring S) ≪≫ₗ
    _root_.TensorProduct.lidOfCompatibleSMul P.Ring S P.Cotangent ≪≫ₗ
    (liftEquiv P).symm).toModuleIso

end Algebra.Extension.NaiveCotangent
