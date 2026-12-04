/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.ObjectProperty.AffineDescent
public import ReasLib.RingTheory.RingHom.FaithfullyFlat.Noetherian

/-!
# Locally Noetherian schemes and fppf descent

This module brings together the theory of locally Noetherian schemes and
imports for affine descent of scheme properties along fppf covers. On the
ring side, it re-exports the theory of descent of Noetherianity along
faithfully flat ring homomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsLocallyNoetherian

end AlgebraicGeometry.IsLocallyNoetherian
