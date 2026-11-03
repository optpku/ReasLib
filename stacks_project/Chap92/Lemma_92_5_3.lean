/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.Finiteness
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Evaluation
import StacksCheckRecall

/-!
# Finite cohomology of derived lower shriek

Lemma 92.5.3 records that if `A` is Noetherian, `A → B` is of finite type, and an
`underline{B}`-module on `C_{B/A}` takes finite values on finite-type polynomial objects,
then every cohomology module of `Lπ!(F)` is a finite `B`-module.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial (ofMvPolynomial)
open scoped CategoryTheory

universe u q q'

namespace Algebra.PolynomialSite

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [Algebra.FiniteType A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

/- Lemma 92.5.3. Let `A` be a Noetherian ring, let `A → B` be a finite type ring map, and
let `π` and `underline{B}` be as in 92.4.0.1. If `F` is an `underline{B}`-module on
`C_{B/A}` such that `F.obj Y` is a finite `B`-module whenever the source of `Y` is a
finite-type polynomial `A`-algebra, then every cohomology module of `Lπ!(F)` is a finite
`B`-module. -/

/- If `F` takes finite `B`-module values on every augmentation
`α : MvPolynomial ι A →ₐ[A] B` with `ι` finite, then every cohomology module of `Lπ!(F)`
is a finite `B`-module. -/

end Algebra.PolynomialSite
