/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Functor
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.Correspondence
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.ChowGroup.FieldFundamental
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward

/-!
# De Rham cohomology and Weil cohomology

This module collects the graded de Rham cohomology and degree-two action
interfaces over a field of characteristic zero. It brings them together
with the correspondence interface for classical Weil theories and with
Chow groups, including relative cycles, fundamental classes over a field,
and pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {k : Type u} [Field k] [CharZero k]

end AlgebraicGeometry.Scheme.DeRham
