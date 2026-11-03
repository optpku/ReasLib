/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.Restriction
import StacksCheckRecall

/-!
# Restriction of pre-equivalence relations and quotient sheaves

Restriction induces an injective map of fppf quotient sheaves, and a sheaf-surjective
morphism, in particular a singleton fppf covering, induces an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 78.19.6. Restricting a pre-equivalence relation induces an injective map
of quotient sheaves. It is an isomorphism if the morphism is surjective as a map
of sheaves, in particular if it is a singleton fppf covering. -/

