/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap91.Lemma_91_2_3
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne
public import ReasLib.RingTheory.RingHom.SquareZero.Presentation
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

universe u

/-!
# Ext¹ of a polynomial presentation and the class of a square-zero algebra extension

For a polynomial presentation α : P → B of an A-algebra B, Ext¹_B(NL(α), N) is
the Hom-coker of G.toExtension.cotangentComplex. A square-zero A-algebra
extension of B by N lifts α through B' → B, and algebraExtensionEquiv sends
the extension to the resulting class of J/J² → N.
-/

/- Remark 91.2.4 (1) Let A → B and N be as in Lemma 91.2.3. Let α : P → B be a
presentation of B over A. With J = Ker(α), the naive cotangent complex is
G.toExtension.cotangentComplex : J/J² → Ω[P⁄A] ⊗[P] B, and its Ext¹ group is
the displayed Hom-cokernel. -/

/- Remark 91.2.4 (2) A square-zero A-algebra extension 0 → N → B' → B → 0 as in
Lemma 91.2.3 lifts α to an A-algebra map P → B'. The restriction of the lift to
J factors through J/J² → N, and the classification equivalence sends the
extension to that class in the displayed cokernel. -/

