/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap60.Situation_60_7_5
public import stacks_project.Chap60.«60_8_1_2_CrystallineObject»
public import stacks_project.Chap60.Lemma_60_3_1_SquareZero
public import stacks_project.Chap60.Lemma_60_12_3_Differentials
public import stacks_project.Chap60.«60_9_1_1_Site»
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
import Mathlib.Tactic.CrossRefAttribute

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.IsFirstOrderThickening
open CrystallineObject
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.SquareZeroExtension
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

open AlgebraicGeometry.Scheme.Crystalline

noncomputable section

universe u

namespace CrystallineObject.FirstOrderThickening

end CrystallineObject.FirstOrderThickening
