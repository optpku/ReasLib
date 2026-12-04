/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Cohen-Macaulay rings and local geometry of scheme morphisms

This module re-exports the imports for studying morphisms of scheme germs
étale-locally, together with the local rings and residue fields at distinguished
points of scheme-theoretic fibres. It also exports the theory of Cohen-Macaulay
rings, including equality of depth and Krull dimension at their prime
localizations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Germ
namespace MorphismProperty

end MorphismProperty
end AlgebraicGeometry.Scheme.Germ
