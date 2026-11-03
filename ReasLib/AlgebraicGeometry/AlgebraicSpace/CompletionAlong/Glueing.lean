/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import Mathlib.Logic.Function.Basic

/-!
# Rig glueing of morphisms

A morphism out of a locally Noetherian algebraic space is uniquely determined
by its restrictions to a complementary open and to the completion along the
closed subset, and every compatible pair of such restrictions glue when the
modification is proper and an isomorphism over that open.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

namespace GlueingHom

end GlueingHom

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
