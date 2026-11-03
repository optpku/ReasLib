/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Specialization.BaseChange
import StacksCheckRecall

/-!
# Lemma 62.4.3

Specialization of cycles over a discrete valuation ring commutes with
field-extension base change along an extension of discrete valuation rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.AffineBaseChange

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

/- Lemma 62.4.3: if `R'/R` is an extension of discrete valuation rings inducing
fraction field extension `K'/K` and residue field extension `κ'/κ`, and `X` is
locally of finite type over `R`, then specialization of `r`-cycles on
`X' = X_{R'}` commutes with the field-extension base-change maps on generic
and special fibres. -/

/- Specialization of an `r`-cycle on the generic fibre of `X / R`, then base
change to the special fibre of `X' / R'`, agrees with base change on the
generic fibre followed by specialization over `R'`. -/

end AlgebraicGeometry.CycleGroup
