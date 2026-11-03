/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.EtaleFreeOpen
public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient
public import ReasLib.RingTheory.Flatness.MittagLeffler.Colimit
public import ReasLib.RingTheory.Flatness.MittagLeffler.Equiv
public import ReasLib.RingTheory.Flatness.MittagLeffler.Projective

/-!
# Mittag-Leffler modules over henselian local rings

Finite flat modules over essentially finite-type local algebras over a henselian local ring
have free directed presentations with closed-fiber-injective transition maps and are
Mittag-Leffler over the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Module.Flat

end Module.Flat

namespace Module.MittagLeffler

end Module.MittagLeffler
