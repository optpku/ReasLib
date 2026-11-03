/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.QuasiFinite

/-!
# Conditions on fibres and quasi-finiteness

These six clauses record the implication diagram for a locally finite-type
morphism of algebraic spaces and a field-valued representative of the target point.
They compare finite and discrete fibres, the two dimension notions, and
quasi-finiteness at all points of the set-theoretic fibre. Decency supplies the
additional implications and equivalences.

The source writes dimension equal to zero. Here zero-dimensionality means
dimension at most zero, so that empty fibres are included: their dimensions
are bottom (the source's dimension of the empty space is minus infinity).
No nonemptiness hypothesis is imposed. The finite-field-fibre implication is
valid for arbitrary morphisms, without a finite-type hypothesis.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.18.10. Conditions (5), (6), (7), and (8) are equivalent. -/

/- Finite field-valued fibres give finite set-theoretic fibres: (4) implies (1). -/

/- For a decent morphism, (4) implies (5). -/

/- For a decent target, (2), (3), (5), (6), (7), and (8) are equivalent. -/

/- For decent source and target, (1) implies (8), hence (2), (3), and (5)–(8). -/

/- For decent source and target, (1) also implies (4). -/

