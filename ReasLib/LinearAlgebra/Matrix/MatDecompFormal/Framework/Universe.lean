/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
-/
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Matrix Universe

The matrix universes package varying index types together with their finite
enumerations, decidable equality, linear orders, and matrix entries.
Their projections expose the index types directly for dimension-changing recursion.
-/

namespace MatDecompFormal.Framework

universe r u v

/-- Rectangular matrices with independently varying row and column types,
each equipped with finite enumeration, decidable equality, and a linear order. -/
def RectUniverse (R : Type r) :=
  Σ ι : Type u, Σ κ : Type v,
    Fintype ι × DecidableEq ι × LinearOrder ι ×
      Fintype κ × DecidableEq κ × LinearOrder κ × Matrix ι κ R

namespace RectUniverse

/-- The row index type of a rectangular matrix universe. -/
def ι {R : Type r} (x : RectUniverse.{r, u, v} R) : Type u :=
  x.1

/-- The column index type of a rectangular matrix universe. -/
def κ {R : Type r} (x : RectUniverse.{r, u, v} R) : Type v :=
  x.2.1

/-- The stored finite enumeration of the row index type. -/
instance fintype_ι {R : Type r} (x : RectUniverse R) : Fintype x.ι :=
  x.2.2.1

/-- The stored decidable equality on the row index type. -/
instance decEq_ι {R : Type r} (x : RectUniverse R) : DecidableEq x.ι :=
  x.2.2.2.1

/-- The stored linear order on the row index type. -/
instance linOrder_ι {R : Type r} (x : RectUniverse R) : LinearOrder x.ι :=
  x.2.2.2.2.1

/-- The stored finite enumeration of the column index type. -/
instance fintype_κ {R : Type r} (x : RectUniverse R) : Fintype x.κ :=
  x.2.2.2.2.2.1

/-- The stored decidable equality on the column index type. -/
instance decEq_κ {R : Type r} (x : RectUniverse R) : DecidableEq x.κ :=
  x.2.2.2.2.2.2.1

/-- The stored linear order on the column index type. -/
instance linOrder_κ {R : Type r} (x : RectUniverse R) : LinearOrder x.κ :=
  x.2.2.2.2.2.2.2.1

/-- The matrix on the stored row and column index types. -/
def A {R : Type r} (x : RectUniverse R) : Matrix x.ι x.κ R :=
  x.2.2.2.2.2.2.2.2

/-- Package a rectangular matrix with the supplied enumeration, equality
decision procedure, and linear order on each axis. -/
def ofMatrixWith {R : Type r} {ι : Type u} {κ : Type v}
    (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι)
    (fκ : Fintype κ) (dκ : DecidableEq κ) (oκ : LinearOrder κ)
    (A : Matrix ι κ R) : RectUniverse.{r, u, v} R :=
  ⟨ι, κ, fι, dι, oι, fκ, dκ, oκ, A⟩

/-- Package a rectangular matrix with the inferred index instances on each axis. -/
@[simp] def ofMatrix {R : Type r} {ι : Type u} {κ : Type v}
    [fι : Fintype ι] [dι : DecidableEq ι] [oι : LinearOrder ι]
    [fκ : Fintype κ] [dκ : DecidableEq κ] [oκ : LinearOrder κ]
    (A : Matrix ι κ R) : RectUniverse.{r, u, v} R :=
  ofMatrixWith fι dι oι fκ dκ oκ A

section

variable {R : Type r} {ι : Type u} {κ : Type v}
    (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι)
    (fκ : Fintype κ) (dκ : DecidableEq κ) (oκ : LinearOrder κ)
    (M : Matrix ι κ R)

/-- Packaging a rectangular matrix recovers its original row type. -/
@[simp] theorem ofMatrixWith_ι :
    (ofMatrixWith fι dι oι fκ dκ oκ M).ι = ι := rfl

/-- Packaging a rectangular matrix recovers its original column type. -/
@[simp] theorem ofMatrixWith_κ :
    (ofMatrixWith fι dι oι fκ dκ oκ M).κ = κ := rfl

/-- Packaging a rectangular matrix preserves its entries. -/
@[simp] theorem ofMatrixWith_A :
    (ofMatrixWith fι dι oι fκ dκ oκ M).A = M := rfl

end

end RectUniverse

/-- Positive rectangular universe objects are those whose row/column cardinals are nonzero. -/
abbrev PosRectUniverse (R : Type*) :=
  { x : RectUniverse R // 0 < Fintype.card x.ι ∧ 0 < Fintype.card x.κ }

/-- Square matrices with a varying common index type equipped with finite
enumeration, decidable equality, and a linear order. -/
def SquareUniverse (R : Type r) :=
  Σ ι : Type u, Fintype ι × DecidableEq ι × LinearOrder ι × Matrix ι ι R

namespace SquareUniverse

/-- The common row and column index type of a square matrix universe. -/
def ι {R : Type r} (x : SquareUniverse.{r, u} R) : Type u :=
  x.1

/-- The stored finite enumeration of the common index type. -/
instance fintype_ι {R : Type r} (x : SquareUniverse R) : Fintype x.ι :=
  x.2.1

/-- The stored decidable equality on the common index type. -/
instance decEq_ι {R : Type r} (x : SquareUniverse R) : DecidableEq x.ι :=
  x.2.2.1

/-- The stored linear order on the common index type. -/
instance linOrder_ι {R : Type r} (x : SquareUniverse R) : LinearOrder x.ι :=
  x.2.2.2.1

/-- The square matrix on the stored index type. -/
def A {R : Type r} (x : SquareUniverse R) : Matrix x.ι x.ι R :=
  x.2.2.2.2

/-- Package a square matrix with the supplied enumeration, equality decision
procedure, and linear order on its common index type. -/
def ofMatrixWith {R : Type r} {ι : Type u}
    (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι)
    (A : Matrix ι ι R) : SquareUniverse.{r, u} R :=
  ⟨ι, fι, dι, oι, A⟩

/-- Package a square matrix with the inferred instances on its common index type. -/
@[simp] def ofMatrix {R : Type r} {ι : Type u}
    [fι : Fintype ι] [dι : DecidableEq ι] [oι : LinearOrder ι]
    (A : Matrix ι ι R) : SquareUniverse.{r, u} R :=
  ofMatrixWith fι dι oι A

/-- Packaging a square matrix recovers its original index type. -/
@[simp] theorem ofMatrixWith_ι {R : Type r} {ι : Type u}
    (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι) (M : Matrix ι ι R) :
    (ofMatrixWith fι dι oι M).ι = ι := rfl

/-- Packaging a square matrix preserves its entries. -/
@[simp] theorem ofMatrixWith_A {R : Type r} {ι : Type u}
    (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι) (M : Matrix ι ι R) :
    (ofMatrixWith fι dι oι M).A = M := rfl

end SquareUniverse

/-- Positive-dimensional square universe objects. -/
abbrev PosSquareUniverse (R : Type*) :=
  { x : SquareUniverse R // 0 < Fintype.card x.ι }

end MatDecompFormal.Framework
