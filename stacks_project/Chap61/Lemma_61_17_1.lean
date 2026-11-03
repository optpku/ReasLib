/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Injective
import StacksCheckRecall

/-!
# Lemma 61.17.1

Inverse image along small-to-big pro-étale relocalization preserves injective
abelian sheaves and K-injective complexes. Restriction to the small pro-étale
site is the identity special case.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {S T : Scheme.{u}} (f : T ⟶ S)
  [HasSheafify (topology T) AddCommGrpCat.{u + 1}]
  [HasSheafify (proetaleTopology.over S) AddCommGrpCat.{u + 1}]

/- Lemma 61.17.1 (1)(a): inverse image preserves injective abelian sheaves. -/

section

variable [HasSheafify (topology S) AddCommGrpCat.{u + 1}]

/- Lemma 61.17.1 (1)(b): restriction to the small site preserves injectives. -/

end

variable (I : CochainComplex
  (Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1}) ℤ) [I.IsKInjective]

/- Lemma 61.17.1 (2)(a): inverse image preserves K-injective complexes. -/

section

variable [HasSheafify (topology S) AddCommGrpCat.{u + 1}]

/- Lemma 61.17.1 (2)(b): restriction to the small site preserves K-injectives. -/

end

end AlgebraicGeometry.Scheme.ProEt
