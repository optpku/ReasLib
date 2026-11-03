/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Immersion
import StacksCheckRecall

/-!
# Immersions induce embeddings of points of algebraic stacks

An immersion of algebraic stacks induces a topological embedding of underlying
point spaces onto a locally closed subset. Closed immersions induce closed
embeddings, and open immersions induce open embeddings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 100.9.6: an immersion of algebraic stacks induces a topological
embedding onto a locally closed subset of the canonical point space. Closed
and open immersions induce closed and open embeddings, respectively. -/

