/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SimplicialLowerShriek
public import ReasLib.CategoryTheory.Localization.FormalIso
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.ExtraDegeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy.Homotopy
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented simplicial ring sheaves

An augmentation of a simplicial ring sheaf to a constant ring sheaf produces a module-valued
derived lower shriek with a comparison to the derived lower shriek of additive sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

-- The exposed comparisons use private formal reverse-component implementations.
set_option backward.privateInPublic true

universe u v w

namespace CategoryTheory.SimplicialSite.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{max u v, w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify (SimplicialSite.topology J) AddCommGrpCat.{w}]
variable [GrothendieckTopology.WEqualsLocallyBijective
  (SimplicialSite.topology J) AddCommGrpCat.{w}]
variable [GrothendieckTopology.HasSheafCompose (SimplicialSite.topology J)
  (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The constant simplicial commutative-ring sheaf associated to `𝒪`. -/
@[stacks 09D3 "constant simplicial structure sheaf"]
abbrev constantStructureSheaf (𝒪 : Sheaf J CommRingCat.{w}) :
    SimplicialObject (Sheaf J CommRingCat.{w}) :=
  (SimplicialObject.const (Sheaf J CommRingCat.{w})).obj 𝒪

section ConstantComparison

variable (𝒪 : Sheaf J CommRingCat.{w})

namespace constantLowerShriek

end constantLowerShriek

end ConstantComparison

end CategoryTheory.SimplicialSite.Derived
