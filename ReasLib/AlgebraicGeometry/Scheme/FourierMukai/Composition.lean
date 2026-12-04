/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.FourierMukai

/-!
# Ingredients for composing Fourier–Mukai transforms

This module brings together the derived pullback, tensor product, and
pushforward used in Fourier–Mukai transforms with quasi-coherent cohomology.
It also re-exports scheme pullbacks, flatness, quasi-compactness,
quasi-separatedness, and the stalkwise Tor-independence condition for
schemes over a common base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

end AlgebraicGeometry.Scheme.FourierMukai
