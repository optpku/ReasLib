/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary

/-!
# Lax squares of morphisms of ringed topoi

This neutral leaf bundles four morphisms of ringed topoi and a forward `2`-cell between their
two composites.  Invertibility is kept as a Prop-valued companion, so users can request a
pseudo-commutative square without selecting inverse data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w

namespace RingedSite.ToposHom

end RingedSite.ToposHom
