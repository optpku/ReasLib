/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ShortComplex.Stability

/-!
# Stable Biproducts of Chain Complexes

This leaf transports the stable biproduct construction for short complexes to
`ℕ`-indexed chain complexes.  The primitive construction is the degree-zero
short complex; the only vanishing data needed for its inverse is in degree `2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

noncomputable section

namespace CategoryTheory.ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

end CategoryTheory.ChainComplex

namespace CategoryTheory.ChainComplex.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : _root_.ChainComplex C ℕ}

/-- The degree-zero short-complex homotopy equivalence induced by a homotopy
equivalence of `ℕ`-indexed chain complexes. -/
noncomputable def toShortComplex (e : _root_.HomotopyEquiv A B) :
    ShortComplex.HomotopyEquiv (A.sc 0) (B.sc 0) where
  hom := (shortComplexFunctor C (ComplexShape.down ℕ) 0).map e.hom
  inv := (shortComplexFunctor C (ComplexShape.down ℕ) 0).map e.inv
  homotopyHomInvId := e.homotopyHomInvId.toShortComplex 0
  homotopyInvHomId := e.homotopyInvHomId.toShortComplex 0

section

variable [HasBinaryBiproducts C]

/-- The canonical transport from the degree-zero short-complex source biproduct
to the degree-one/degree-zero chain-complex biproduct. -/
noncomputable def stableBiprodSourceIso (A B : _root_.ChainComplex C ℕ) :
    (A.sc 0).X₁ ⊞ (B.sc 0).X₂ ≅ A.X 1 ⊞ B.X 0 :=
  biprod.mapIso
    (A.XIsoOfEq (_root_.ChainComplex.prev ℕ 0))
    (B.XIsoOfEq rfl)

/-- The canonical transport from the degree-zero short-complex target biproduct
to the degree-one/degree-zero chain-complex biproduct. -/
noncomputable def stableBiprodTargetIso (A B : _root_.ChainComplex C ℕ) :
    (B.sc 0).X₁ ⊞ (A.sc 0).X₂ ≅ B.X 1 ⊞ A.X 0 :=
  biprod.mapIso
    (B.XIsoOfEq (_root_.ChainComplex.prev ℕ 0))
    (A.XIsoOfEq rfl)

/-- Stacks 00S3: the stable biproduct morphism induced by a homotopy equivalence
of `ℕ`-indexed chain complexes. -/
@[stacks 00S3 "chain-complex stable biproduct morphism"]
noncomputable def stableBiprodHom (e : _root_.HomotopyEquiv A B) :
    A.X 1 ⊞ B.X 0 ⟶ B.X 1 ⊞ A.X 0 :=
  (stableBiprodSourceIso A B).inv ≫
    CategoryTheory.ShortComplex.HomotopyEquiv.stableBiprodHom (toShortComplex e) ≫
      (stableBiprodTargetIso A B).hom

end

end CategoryTheory.ChainComplex.HomotopyEquiv
