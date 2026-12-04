/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
public import ReasLib.RingTheory.RingHom.Fiber.Local
public import ReasLib.Topology.KrullDimension.Local

/-!
# Fiber dimension imports for upper shriek

This module re-exports the upper shriek construction together with local rings of
residue-field fibers and local topological Krull dimension. A point of the target
spectrum selects a prime in the fiber over its image, and localization at that prime
gives the local fiber ring. The imports also provide module localization at primes and the
embedding of modules into the derived category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
