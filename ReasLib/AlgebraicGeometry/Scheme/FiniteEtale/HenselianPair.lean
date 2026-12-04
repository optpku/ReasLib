/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian

/-!
# Imports for finite étale covers of Henselian pairs

These imports provide finite étale covers and pullback alongside Henselian pairs
and proper morphisms. They include the closed immersion `Spec (R ⧸ I) ⟶ Spec R`
and the corresponding ideal sheaf on `Spec R`, which provide the geometric setting
for restriction along the quotient of a Henselian pair.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
