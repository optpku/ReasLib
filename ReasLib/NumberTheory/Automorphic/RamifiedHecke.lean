/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import ReasLib.NumberTheory.Automorphic.RamifiedCuspForm
public import ReasLib.NumberTheory.Automorphic.Eigenform
public import ReasLib.NumberTheory.Automorphic.Hecke

/-!
# Spherical Hecke operators for general linear groups
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Matrix
open Finset TopologicalSpace
open scoped RestrictedProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- The Grassmannian of `i`-planes in `κ(v)^n`, indexing left `GL(O_v)`-cosets
in the spherical double coset of `diag(π^{-1}^i, 1^{n-i})`. -/
structure HeckeCosetIndex (n : ℕ) (v : closedPoints X.left) (i : ℕ) where
  /-- The underlying `i`-plane in `κ(v)^n`. -/
  carrier : Submodule (X.left.residueField v.1)
    (Fin n → X.left.residueField v.1)
  /-- The packaged subspace has finite rank `i`. -/
  finrank_eq : Module.finrank (X.left.residueField v.1) carrier = i

/-- Package an `i`-plane in `κ(v)^n` as a spherical Hecke-coset index. -/
def HeckeCosetIndex.of (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (carrier : Submodule (X.left.residueField v.1)
      (Fin n → X.left.residueField v.1))
    (finrank_eq : Module.finrank (X.left.residueField v.1) carrier = i) :
    HeckeCosetIndex X n v i :=
  ⟨carrier, finrank_eq⟩

/-- Submodules of a finite vector space over a finite residue field are finite. -/
instance instFinite_submodule (n : ℕ) (v : closedPoints X.left)
    [Finite (X.left.residueField v.1)] :
    Finite
      (Submodule (X.left.residueField v.1)
        (Fin n → X.left.residueField v.1)) :=
  Finite.of_injective
    (SetLike.coe :
      Submodule (X.left.residueField v.1) (Fin n → X.left.residueField v.1) →
        Set (Fin n → X.left.residueField v.1))
    SetLike.coe_injective

/-- The finite set of all subspaces of the prescribed dimension. -/
def HeckeCosetIndex.elems (n : ℕ) (v : closedPoints X.left) (i : ℕ)
    [Finite (X.left.residueField v.1)] : Finset (HeckeCosetIndex X n v i) :=
  open Classical in
  (let indexType := {W : Submodule (X.left.residueField v.1)
      (Fin n → X.left.residueField v.1) //
      Module.finrank (X.left.residueField v.1) W = i}
   (Fintype.ofFinite indexType).elems).image
    (fun W ↦ HeckeCosetIndex.of X n v W.1 W.2)

/-- Complementary subspace to an `i`-plane in `κ(v)^n`. -/
def grassmannianComplement (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (W : HeckeCosetIndex X n v i) :
    Submodule (X.left.residueField v.1) (Fin n → X.left.residueField v.1) :=
  LinearMap.ker W.carrier.subtype.leftInverse

/-- A basis of the `i`-plane `W`. -/
def grassmannianWBasis (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (W : HeckeCosetIndex X n v i) :
    Module.Basis (Fin i) (X.left.residueField v.1) W.carrier :=
  Module.finBasisOfFinrankEq (X.left.residueField v.1) W.carrier W.finrank_eq

/-- A basis of the complementary subspace to `W`. -/
def grassmannianComplBasis (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (W : HeckeCosetIndex X n v i) :
    Module.Basis (Fin (n - i)) (X.left.residueField v.1)
      (grassmannianComplement X n v W) :=
  let hsum :=
    Submodule.finrank_add_eq_of_isCompl
      (LinearMap.isCompl_of_proj
        (LinearMap.leftInverse_apply_of_inj W.carrier.ker_subtype))
  Module.finBasisOfFinrankEq (X.left.residueField v.1)
    (grassmannianComplement X n v W)
    (Nat.eq_sub_of_add_eq
      ((Nat.add_comm
          (Module.finrank (X.left.residueField v.1)
            (grassmannianComplement X n v W))
          i).trans
        (((Eq.symm
              (congrArg
                (fun m : ℕ ↦
                  Nat.add m
                    (Module.finrank (X.left.residueField v.1)
                      (grassmannianComplement X n v W)))
                W.finrank_eq)).trans hsum).trans
          (Module.finrank_fin_fun (X.left.residueField v.1)))))

/-- A basis of `κ(v)^n` whose first `i` vectors span `W` and whose remaining
vectors span a complementary subspace. -/
def grassmannianFrameBasis (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (W : HeckeCosetIndex X n v i) :
    Module.Basis (Fin i ⊕ Fin (n - i)) (X.left.residueField v.1)
      (Fin n → X.left.residueField v.1) :=
  ((grassmannianWBasis X n v W).prod (grassmannianComplBasis X n v W)).map
    (Submodule.prodEquivOfIsCompl W.carrier (grassmannianComplement X n v W)
      (LinearMap.isCompl_of_proj
        (LinearMap.leftInverse_apply_of_inj W.carrier.ker_subtype)))

/-- Residue-level frame in `GL (Fin n, κ(v))` whose first `i` columns are a
basis of `W` and whose remaining columns complete it to a basis of `κ(v)^n`. -/
def grassmannianResidueMatrix (n : ℕ) (v : closedPoints X.left) {i : ℕ}
    (W : HeckeCosetIndex X n v i) :
    Matrix (Fin n) (Fin n) (X.left.residueField v.1) :=
  fun row col ↦
    if h : i ≤ n then
      ((grassmannianFrameBasis X n v W).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))) col :
        Fin n → X.left.residueField v.1) row
    else if row = col then 1 else 0

end AlgebraicGeometry.SchemeOverField
