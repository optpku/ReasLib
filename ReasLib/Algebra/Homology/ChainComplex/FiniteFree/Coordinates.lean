/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coordinates for bounded finite free complexes

This leaf owns the coordinate-facing operations attached to
`FiniteFreeComplex`: entries of a displayed differential, the rank profile
after deleting two adjacent coordinates, and the canonical head--tail split
of a standard finite free module.  The declarations are independent of the
chapter argument that first uses them, so matrix and basis-change consumers
can import this leaf directly.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits ChainComplex Matrix

noncomputable section

namespace FiniteFreeComplex

variable {e : ℕ}

/-! ### Rank profiles -/

/-- Removing one distinguished coordinate in each of two adjacent degrees. -/
@[stacks 00MS "rank profile after removing adjacent coordinates"]
def splitRank (n : Fin (e + 1) → ℕ) (i : Fin e) : Fin (e + 1) → ℕ :=
  fun j ↦ if j = i.succ ∨ j = i.castSucc then n j - 1 else n j

namespace splitRank

/-! The rank profile measure decreases whenever a positive source coordinate is removed. -/

end splitRank

section Differential

variable {R : Type u} [Ring R]

/-! ### Differential coordinates -/

/-- The entry of the displayed differential in the chosen standard coordinates. -/
@[stacks 00MS "coordinate entry of a finite free differential"]
def diffEntry (C : _root_.FiniteFreeComplex R e) (i : Fin e)
    (a : Fin (C.rank i.succ)) (b : Fin (C.rank i.castSucc)) : R :=
  C.diffAt i (Pi.single a 1) b

end Differential

section Recoordinate

variable {R : Type u} [Ring R]

/-- A degreewise automorphism of the chosen standard coordinate modules of a finite free
complex. -/
abbrev CoordinateAutomorphism (C : _root_.FiniteFreeComplex R e) :=
  ∀ j : Fin (e + 1), ModuleCat.of R (C.term j) ≅ ModuleCat.of R (C.term j)

/-- Change the chosen coordinates of a finite free complex without changing its underlying chain
complex or rank profile. -/
@[stacks 00MS "degreewise finite-free coordinate change"]
def recoordinate (C : _root_.FiniteFreeComplex R e) (u : C.CoordinateAutomorphism) :
    _root_.FiniteFreeComplex R e where
  toChainComplex := C.toChainComplex
  isZero_toChainComplex_X := C.isZero_toChainComplex_X
  rank := C.rank
  termIso j := C.termIso j ≪≫ u j

namespace recoordinate

end recoordinate

end Recoordinate

section HeadTail

variable {R : Type u} [Semiring R]

/-- The standard free module on `Fin (n + 1)` split into tail coordinates and one head coordinate. -/
@[stacks 00MT "head-tail coordinate equivalence"]
noncomputable def headTailEquiv (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × (Fin 1 → R) :=
  let e₀ : (Fin (n + 1) → R) ≃ₗ[R] (R × (Fin n → R)) :=
    (LinearEquiv.piCongrLeft R (fun _ ↦ R) (finSuccEquiv n)) ≪≫ₗ
      LinearEquiv.piOptionEquivProd R
  let e₁ : (R × (Fin n → R)) ≃ₗ[R] ((Fin n → R) × R) :=
    LinearEquiv.prodComm R R (Fin n → R)
  let e₂ : ((Fin n → R) × R) ≃ₗ[R] ((Fin n → R) × (Fin 1 → R)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R (Fin n → R))
      (LinearEquiv.funUnique (Fin 1) R R).symm
  e₀ ≪≫ₗ e₁ ≪≫ₗ e₂

namespace headTailEquiv

end headTailEquiv

end HeadTail

section ModuleCat

variable {R : Type u} [Ring R]

/-- The head--tail equivalence viewed as a `ModuleCat` biproduct isomorphism. -/
@[stacks 00MT "head-tail module biproduct equivalence"]
noncomputable def headTailIso (n : ℕ) :
    ModuleCat.of R (Fin (n + 1) → R) ≅
      biprod (ModuleCat.of R (Fin n → R)) (ModuleCat.of R (Fin 1 → R)) :=
  (headTailEquiv (R := R) n).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (ModuleCat.of R (Fin n → R)) (ModuleCat.of R (Fin 1 → R))).symm

namespace headTailIso

end headTailIso

end ModuleCat

end FiniteFreeComplex

end
