/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Simplicial.HomCech
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe w v u

/- Lemma 85.17.2. The unaugmented Čech complex of a hypercovering is canonically
identified with the internal-Hom complex of its free abelian sheaves.
A hypercovering supplies the underlying simplicial formal coproduct used in this
more general comparison. -/

