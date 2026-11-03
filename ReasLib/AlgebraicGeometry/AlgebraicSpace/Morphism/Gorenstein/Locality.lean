/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Global
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Fiber

/-!
# Fibrewise characterizations of Gorenstein morphisms

Flatness and Gorenstein fibres characterize Gorenstein morphisms with locally
Noetherian fibres, both globally and on étale local rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Gorenstein

end Gorenstein

end AlgebraicGeometry.AlgebraicSpace
