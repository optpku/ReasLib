/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence.Affine
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence.BaseChange

/-!
# Base change and Tor independence of schemes

This module brings together flat morphisms and scheme pullbacks with the affine
setup for Tor independence. It also imports change of rings for Tor and Tor
independence of modules, which give the algebraic setting for flat extension of
scalars.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentOver

end AlgebraicGeometry.Scheme.TorIndependentOver
