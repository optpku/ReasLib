/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.RingTheory.Topology.Adic.Weakly
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan

/-!
# Types of affine formal algebraic spaces on a chosen big fppf site

Noetherian, adic, weakly adic, classical, and countably indexed properties of
sheaves on a chosen big fppf site, together with their implication instances.
Adic, weakly adic, and classical presentations use a neighborhood basis of
(weak) ideals of definition. Presentation witnesses remain existential.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsNoetherianAffine

end IsNoetherianAffine

namespace IsAdicAffine

end IsAdicAffine

namespace IsWeaklyAdicAffine

end IsWeaklyAdicAffine

namespace IsClassicalAffine

end IsClassicalAffine

namespace IsCountablyIndexedAffine

end IsCountablyIndexedAffine

end AlgebraicGeometry
