/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion.Reduction
import StacksCheckRecall

/-!
# Closed immersions from monomorphisms through the reduction

A morphism of formal algebraic spaces that is representable by algebraic
spaces, a monomorphism, through which the reduction of the target factors,
and that is locally of finite type or has locally Noetherian target, is a
closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 87.27.7: A representable monomorphism containing the target reduction
is a closed immersion if it is locally of finite type or the target is locally
Noetherian. -/

