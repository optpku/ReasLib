/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.FormalModification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FormalModification

/-!
# Algebraization of formal modifications

Formal modifications of completions along closed subsets of locally Noetherian
algebraic spaces algebraize uniquely to proper morphisms that are isomorphisms
over the complementary open.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
