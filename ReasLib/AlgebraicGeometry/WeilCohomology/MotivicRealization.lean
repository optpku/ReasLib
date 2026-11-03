/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.GradedObject.Single
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Functor
public import ReasLib.AlgebraicGeometry.ChowMotive.Monoidal
public import ReasLib.AlgebraicGeometry.ChowMotive.Tate
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.GraphEvaluation
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.GradedObject.Duality
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import ReasLib.CategoryTheory.Monoidal.Duality.Functor

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

universe u v

namespace ChowMotive

open AlgebraicGeometry AlgebraicGeometry.Correspondence
open TopologicalSpace

variable {k : Type u} [Field k]

namespace Tate

end Tate

end ChowMotive

namespace WeilCohomology.MotivicRealization

open AlgebraicGeometry AlgebraicGeometry.Correspondence
open TopologicalSpace
open CategoryTheory.GradedObject
open CategoryTheory.GradedObject.Monoidal

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]

namespace TateNormalization

end TateNormalization

namespace TateNormalization.Coherent

end TateNormalization.Coherent

namespace ClassicalCore

end ClassicalCore

end WeilCohomology.MotivicRealization
