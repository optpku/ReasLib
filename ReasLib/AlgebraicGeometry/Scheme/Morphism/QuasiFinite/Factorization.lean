/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Normalization

/-!
# Factorizations of quasi-finite morphisms

A quasi-finite morphism between affine schemes factors through an affine scheme as an open
immersion followed by a finite morphism. More generally, a separated quasi-finite morphism to a
quasi-compact quasi-separated scheme factors as a quasi-compact open immersion followed by a
finite morphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace QuasiFinite

end QuasiFinite

end AlgebraicGeometry.Scheme.Hom
