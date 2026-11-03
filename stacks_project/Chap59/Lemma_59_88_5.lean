/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Induction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

/- Lemma 59.88.5 (0F06, explicit local correction): the printed statement
omits nonemptiness of the qcqs base. With a nonempty base, the three original
stability assumptions imply a field-valued witness. The property is allowed
to hold on empty schemes; the correction does not assume otherwise. -/

