/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Presentation.LichtenbaumSchlessinger.Functoriality
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

open CategoryTheory
open HomologicalComplex
open Algebra.Presentation
open scoped TensorProduct ChangeOfRings

universe u

/-!
# Functoriality of the Lichtenbaum–Schlessinger complex

A commutative square of ring maps, together with compatible polynomial
presentations whose relation indices extend along a coproduct, induces a
canonical cochain map of Lichtenbaum–Schlessinger complexes. Tracing the
choices of Lemma 92.13.3, this comparison commutes with cotangent-complex
functoriality in the derived category.
-/

@[expose] public section

/-!
Remark 92.13.4 (Functoriality of the Lichtenbaum-Schlessinger complex)
-/

/-! Remark 92.13.4 (Functoriality of the Lichtenbaum-Schlessinger complex) -/

