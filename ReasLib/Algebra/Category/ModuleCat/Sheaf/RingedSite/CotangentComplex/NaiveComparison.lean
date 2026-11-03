/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Homotopy
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain comparison from the sheaf cotangent complex to the naive cotangent complex

The standard resolution defines the canonical cochain map `L_{B/A} ⟶ NL_{B/A}` of a morphism of commutative
ring sheaves. Degree `0` is the identification of `Ω_{P₀/A} ⊗_{P₀} B` with the self-presentation
`A[B]`, degree `-1` is the face-difference map `Ω_{P₁/A} ⊗_{P₁} B ⟶ I/I²`, and the map
vanishes in degrees `≥ 1` and `≤ -2`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Opposite
open AlgebraicTopology
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open SheafOfModules.RingedSite.NaiveCotangent.Presentation
  renaming Hom → PresentationHom
open scoped Simplicial ZeroObject

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

open CategoryTheory.Sheaf.FreeAlgebra

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

end SheafOfModules.RingedSite.CotangentComplex
