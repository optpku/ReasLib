/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Powered Koszul towers and their quotient towers

For a finite tuple `f`, the powered Koszul complex maps canonically to the quotient by the
corresponding powered-family ideal. This leaf packages those stage maps into a morphism of
sequential derived towers and records its Noetherian pro-isomorphism theorem.

@stack 0921
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace KoszulComplex.PowerTower.Fin

variable {A : Type u} [CommRing A] {r : ℕ}

-- Proof strategy: unfold the two derived stage maps, use naturality of the powered Koszul
-- quotient chain maps, and simplify the `Q.map` and extended-single comparison compositions.

-- Proof strategy: unfold `derivedQuotientComparison` and use the component formula for
-- `NatTrans.ofOpSequence`.

-- Proof strategy: apply the Noetherian Artin-Rees comparison for powered Koszul homology;
-- it makes every homology pro-kernel and pro-cokernel zero, hence the sequential pro-map is an iso.

-- Proof strategy: identify the displayed map with the image of
-- `derivedQuotientProComparison f` under the induced pro-functor and use preservation of isomorphisms.

end KoszulComplex.PowerTower.Fin
