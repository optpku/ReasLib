/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing.Realization
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Completion.Compatibility
import StacksCheckRecall

/-! # Upgrading versal rings to morphisms and compatible comparisons -/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Remark 107.2.9 (Upgrading versal rings)
A versal ring is realized by an actual morphism from its spectrum; the
comparisons below lift to actual morphisms, up to invertible 2-arrows.
-/

#check (AlgebraicGeometry.CompleteLocalSAlgebra.Hom.congr :
  ∀ {S : Scheme.{u}}
    {R R' T T' : CompleteLocalSAlgebra S} (hR : R = R') (hT : T = T')
    (φ : CompleteLocalSAlgebra.Hom R T),
    CompleteLocalSAlgebra.Hom R' T')

#check (AlgebraicGeometry.CompleteLocalSAlgebra.Hom.congr_eq :
  ∀ {S : Scheme.{u}}
    {R R' T T' : CompleteLocalSAlgebra S} (hR : R = R')
    (hT : T = T') (φ : CompleteLocalSAlgebra.Hom R T),
    CompleteLocalSAlgebra.Hom.congr hR hT φ = hR ▸ hT ▸ φ)

