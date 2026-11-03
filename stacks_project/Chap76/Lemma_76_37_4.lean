/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.DenseOpen
import StacksCheckRecall

/-!
# Extending finiteness from a dense open

A flat proper morphism of algebraic spaces is finite if it is finite after
base change to a topologically dense open subspace, and either the morphism
is locally of finite presentation or the open inclusion is quasi-compact.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.37.4. Let S be a scheme. Let f : X ⟶ Y be a flat proper
morphism of algebraic spaces over S. Let V ⟶ Y be an open subspace with
|V| ⊆ |Y| dense such that X_V ⟶ V is finite. If either f is locally of
finite presentation or V ⟶ Y is quasi-compact, then f is finite. -/

end AlgebraicGeometry.AlgebraicSpace
