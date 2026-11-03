/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.Field
import StacksCheckRecall

/-!
# Conditions on a point of an algebraic space locally of finite type over a field

For an algebraic space locally of finite type over a field, a point is closed with
no nontrivial specialization into it if and only if it is isolated, if and only if
the étale-local dimension there vanishes, if and only if the structure morphism is
quasi-finite at that point. If the algebraic space is decent, vanishing of the
local topological Krull dimension of the space of points is equivalent to these.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.18.7: The closed-specialization, isolation, dimension, and
quasi-finiteness conditions are equivalent. -/

/- Lemma 68.18.7: For a decent space, vanishing local topological Krull
dimension is also equivalent to the other four conditions. -/

