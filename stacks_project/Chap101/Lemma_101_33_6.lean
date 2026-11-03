/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth.SourceLocus
import StacksCheckRecall

/-!
# Largest open substack on which a morphism of algebraic stacks is smooth
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Smooth

/- Lemma 101.33.6 (1): Every morphism of algebraic stacks has a largest open
source substack on which its restriction is smooth. -/

/- Lemma 101.33.6 (2): The smooth source locus commutes with smooth precomposition. -/

/- Lemma 101.33.6 (3): The smooth source locus commutes with flat, locally
finitely presented base change. -/

/- Lemma 101.33.6 (4): For a locally finitely presented morphism, the smooth
source locus commutes with flat base change. -/

end AlgebraicGeometry.AlgebraicStack.Smooth
