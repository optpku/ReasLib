/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Descent
import StacksCheckRecall

/-!
# The comparison `U/R ⟶ lim X_i` of fppf sheaves
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- 70.4.1.1: The natural comparison from the quotient of the limiting atlas by its
limiting kernel-pair relation to the inverse limit is an isomorphism of fppf sheaves. -/

