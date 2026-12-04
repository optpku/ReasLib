/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Imports for reconstruction from quasi-coherent modules

This module re-exports categorical equivalences, the pullback and
Fourier–Mukai setup for quasi-coherent modules, and the basic theory of
scheme modules that are invertible under tensor product. The pullback
import supplies quasi-coherence as an object property on the fibers of
the module-sheaf pseudofunctor.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
