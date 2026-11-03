/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme.FieldExtension
import StacksCheckRecall

/-!
# Schematic locus after field extension

A quasi-separated algebraic space over a field that becomes a scheme after some
field-extension base change remains a scheme after base change to the algebraic
closure, and if it is also quasi-compact then it becomes a scheme after a finite
separable extension.

Each check supplies an arbitrary field extension and its scheme-base-change
hypothesis. By existential elimination, this is equivalent to assuming the
existence of such an extension in each source implication.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CommRingCat

universe u

/- Lemma 72.10.2 (1): A quasi-separated algebraic space that becomes a scheme
after a field extension becomes a scheme over the algebraic closure. -/

/- Lemma 72.10.2 (2): A quasi-compact quasi-separated algebraic space that becomes
a scheme after a field extension becomes a scheme over a finite separable extension. -/

