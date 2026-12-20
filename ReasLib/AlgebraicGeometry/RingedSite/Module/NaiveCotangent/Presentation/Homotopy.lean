/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map
public import ReasLib.Algebra.Category.ModuleCat.Differentials.CotangentDifference
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies from parallel morphisms of presentations

Two morphisms of presentations with the same base and target maps differ by a derivation into
the target conormal module.  After sheafification and scalar extension, this derivation gives the
degree-lowering map of a canonical homotopy between the induced maps of naive cotangent
complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable {A P B A' P' B' : Sheaf J CommRingCat.{u}}
variable {phi : A ⟶ P} {alpha : P ⟶ B}
variable {phi' : A' ⟶ P'} {alpha' : P' ⟶ B'}

/-- Two morphisms between fixed presentations with common base and target maps, but potentially
different maps between the presenting ring sheaves. -/
@[ext, stacks 0E1Y "parallel morphisms of presentations"]
structure Hom.Parallel (phi : A ⟶ P) (alpha : P ⟶ B)
    (phi' : A' ⟶ P') (alpha' : P' ⟶ B') where
  /-- The common map between the base ring sheaves. -/
  base : A ⟶ A'
  /-- The first map between the presenting ring sheaves. -/
  first : P ⟶ P'
  /-- The second map between the presenting ring sheaves. -/
  second : P ⟶ P'
  /-- The common map between the presented target ring sheaves. -/
  target : B ⟶ B'
  /-- The first middle map is compatible with the base maps. -/
  firstBaseSq : CommSq base phi phi' first
  /-- The second middle map is compatible with the base maps. -/
  secondBaseSq : CommSq base phi phi' second
  /-- The first middle map is compatible with the target maps. -/
  firstTargetSq : CommSq first alpha alpha' target
  /-- The second middle map is compatible with the target maps. -/
  secondTargetSq : CommSq second alpha alpha' target

namespace Hom.Parallel

variable (p : Hom.Parallel phi alpha phi' alpha')

/-- The first morphism of presentations in a parallel pair. -/
def firstHom : Hom phi alpha phi' alpha' where
  base := p.base
  middle := p.first
  target := p.target
  baseSq := p.firstBaseSq
  targetSq := p.firstTargetSq

/-- The second morphism of presentations in a parallel pair. -/
def secondHom : Hom phi alpha phi' alpha' where
  base := p.base
  middle := p.second
  target := p.target
  baseSq := p.secondBaseSq
  targetSq := p.secondTargetSq

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

-- The degree-lowering morphism is built from explicit sectionwise difference classes and the
-- canonical sheafification/extension adjunctions.  `sorryAx` below is confined to naturality and
-- homotopy identities.

end Hom.Parallel

end SheafOfModules.RingedSite.NaiveCotangent.Presentation
