/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.Generated.OnePthRoot
public import ReasLib.FieldTheory.Separable.Generated.GeometricallyReduced
import StacksCheckRecall

@[expose] public section

/-!
# First Frobenius-root separability criteria

Lemma 10.44.2 (Tag 030W) is a canonical recall block.  The concrete model
`IntermediateField.onePthRootExtension k p` belongs to the purely inseparable
field-extension library, while the independent separability criteria belong to
the `Algebra.IsSeparableOver` namespace.

@stack 030W
-/

/- Lemma 10.44.2 (Tag 030W), first Frobenius-root field. -/
@[stacks 030W]
#check @IntermediateField.onePthRootSubfield

/- Lemma 10.44.2 (Tag 030W), Frobenius linear-independence criterion. -/

/- Lemma 10.44.2 (Tag 030W), reduced first-root base-change criterion. -/

/- Lemma 10.44.2 (Tag 030W), geometric-reducedness criterion.  The source
   assumptions are retained by the `CharP`-scoped owner; the unrestricted
   theorem is checked separately as a stronger shared companion. -/

