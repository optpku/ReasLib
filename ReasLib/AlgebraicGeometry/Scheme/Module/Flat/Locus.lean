/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.RingTheory.Flat.Locus

/-!
# Flatness loci and finite presentation

This module re-exports relative flatness for scheme modules and finite
presentation for scheme morphisms. It also exposes the algebraic flatness
locus of a module over an algebra, the set of primes where its localization
is flat over the base ring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
