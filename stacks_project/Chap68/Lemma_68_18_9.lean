/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.QuasiFinite

/-!
# Conditions on a point in a fibre and quasi-finiteness

For a locally finite-type morphism of algebraic spaces, the four clauses compare
isolation, specialization, local topological and étale-local dimensions, and
quasi-finiteness at a point and an arbitrary compatible field-fibre lift.
The set-theoretic fibre carries its induced topology. Decency of the morphism,
the target, or both spaces supplies the indicated additional implications.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.18.9. Conditions (5), (6), (7), and (8) are equivalent. -/

/- For a decent morphism, condition (4) implies condition (5). -/

/- For a decent target, conditions (2), (3), (5), (6), (7), and (8) are equivalent. -/

/- For decent source and target, all eight conditions are equivalent. -/

