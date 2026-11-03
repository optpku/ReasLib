/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Obstruction
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory HomologicalComplex ComplexShape
open CategoryTheory.Pretriangulated
open Algebra Algebra.Generators Algebra.Extension
open Algebra.Extension.NaiveCotangent
open Algebra.NaiveCotangent.DerivedBaseChange
open RingHom.SquareZeroExtension
open scoped DerivedExt NaiveCotangent DerivedTensorWithAlgebra

/- Remark 91.2.8 (1) In the situation of Lemma 91.2.7, Ext¹_A(NL{A⁄A'}, N) is identified with the derived base-change Ext¹. -/

/- Remark 91.2.8 (2) The derived base-change Ext¹ equals Ext¹ of the underived tensor `NL{A⁄A'} ⊗[A] B`. -/

/- Remark 91.2.8 (3) There is a canonical map of complexes `NL{A⁄A'} ⊗[A] B ⟶ NL{B⁄A'}`. -/

/- Remark 91.2.8 (4) There is a canonical map of complexes `NL{B⁄A'} ⟶ NL{B⁄A}`. -/

/- Remark 91.2.8 (5) If these maps complete to a distinguished triangle, the connecting image of ξ is the obstruction to a solution of 91.2.0.1. -/

