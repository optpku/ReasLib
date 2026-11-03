/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import stacks_project.Chap27.Remark_27_9_2
public import stacks_project.Chap27.Lemma_27_14_1
public import stacks_project.Chap27.Remark_27_14_2_InvertibleLocus

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Scheme.Modules.Invertible
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.TensorCounterexample

variable (k : Type u) [Field k]

end AlgebraicGeometry.Proj.TensorCounterexample
