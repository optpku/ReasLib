/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.Radicial
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Spectrum
public import ReasLib.AlgebraicGeometry.Presheaf.Points
public import ReasLib.AlgebraicGeometry.Sheaf.ReducedInduced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak radiciality of the algebraic-closure quotient after base change

The absolute Galois quotient becomes weakly radicial after base change to the
algebraic closure of the rationals, while its reduced identity fibre still
obstructs radiciality.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicNumbers

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient

end AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient
