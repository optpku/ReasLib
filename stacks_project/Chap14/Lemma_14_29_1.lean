/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Homotopy.Cylinder
import StacksCheckRecall

/-!
@stack 01A2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (A : ChainComplex C ℤ)

/- Lemma 14.29.1 (1): the canonical cylinder of `A` corepresents the functor sending a chain
complex `B` to two maps `A ⟶ B` equipped with a homotopy between them. -/

/- Lemma 14.29.1 (2): the canonical cylinder construction is functorial on `ℤ`-indexed chain
complexes; its action is induced directly by functoriality of homotopy cofibers. -/

/- The two endpoint inclusions and the cylinder projection are reusable natural
transformations. -/
#check HomologicalComplex.cylinder.ι₀.natTrans
#check HomologicalComplex.cylinder.ι₁.natTrans
#check HomologicalComplex.cylinder.π.natTrans
