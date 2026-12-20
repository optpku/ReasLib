/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.Extend
public import ReasLib.Algebra.Homology.Embedding.UpNat
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import ReasLib.CategoryTheory.Homology.ChainShift
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.Koszul.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes and homotopy cofibers of products

Adjoining a scalar to a linear form turns the product-scalar cofiber comparison into the
corresponding comparison for Koszul complexes. The same statement is exposed for finite families.

@stack 0628
@stack 0629
@stack 062B
@stack 062C
-/

@[expose] public section

open CategoryTheory ComplexShape Limits HomologicalComplex ModuleCat exteriorPower
open HomologicalComplex.homotopyCofiber

noncomputable section

universe u

namespace KoszulComplex

variable {R : Type u} [CommRing R]

namespace Cofiber

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- The inverse degree-`n + 1` split map, using the left wedge with `(0, 1)` on the lower
summand. -/
@[stacks 0628 "inverse exterior-power splitting"]
noncomputable def succSplitInv (n : ℕ) :
    (ModuleCat.of R E).exteriorPower n ⊞ (ModuleCat.of R E).exteriorPower (n + 1) ⟶
      (ModuleCat.of R (E × R)).exteriorPower (n + 1) :=
  biprod.desc
    (ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) n ≫
      ModuleCat.ofHom (koszulLeftWedge ((0 : E), (1 : R)) n))
    (ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) (n + 1))

end Cofiber

namespace Family

/-- The canonical linear equivalence splitting the final coordinate from a vector indexed by
`Fin (r + 1)`. -/
@[stacks 0629 "splitting the last coordinate of a finite family"]
noncomputable def snocLinearEquiv (r : ℕ) :
    ((Fin r → R) × R) ≃ₗ[R] (Fin (r + 1) → R) :=
  ((LinearEquiv.piCongrLeft R (fun _ : Option (Fin r) ↦ R) finSuccEquivLast) ≪≫ₗ
      LinearEquiv.piOptionEquivProd R ≪≫ₗ
      LinearEquiv.prodComm R R (Fin r → R)).symm

end Family

namespace Family

end Family
end KoszulComplex
