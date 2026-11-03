/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure.InertiaDiagram
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.InertiaDiagram
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.FunctionFieldExtension
open CategoryTheory EtaleFundamentalGroup Ideal InfiniteGalois IsLocalRing
open integralClosure

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
variable [IsIntegral (Spec (CommRingCat.of A))]
variable [IsIntegrallyClosed A]
variable (hX : (Spec (CommRingCat.of A)).isNormal)
variable (m : Ideal
    (integralClosure A (SeparableClosure (Spec (CommRingCat.of A)).functionField)))
  [m.IsMaximal] [m.LiesOver (maximalIdeal A)]

/- Lemma 58.13.1 -/

