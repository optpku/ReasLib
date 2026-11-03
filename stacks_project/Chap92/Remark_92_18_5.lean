/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Sections
import StacksCheckRecall

/-!
# Canonical maps from objectwise cotangent complexes

Remark 92.18.5 records the canonical map of complexes of `B(U)`-modules
`L(B(U)/A(U)) ⟶ L(φ)(U)`, its compatibility with restriction, and the
identification of `L(φ)` with the sheafification of `U ↦ L(B(U)/A(U))`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Opposite
open SheafOfModules.RingedSite.CotangentComplex
open SheafOfModules.RingedSite

noncomputable section

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

/- Remark 92.18.5. The canonical maps from section-ring cotangent complexes commute
with restriction, and the sheaf cotangent complex is their degreewise sheafification. -/

