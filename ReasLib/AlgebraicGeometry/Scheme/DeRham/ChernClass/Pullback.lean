/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Imports for pullback of de Rham Chern classes

This module collects the de Rham Chern class context and functoriality of the
Picard group under scheme pullback. The Picard group tracks line bundles up to
isomorphism, with tensor product as its group operation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X' X S' S : Scheme.{u}}
variable {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}

namespace ChernClassContext

namespace Pullback

end Pullback

end ChernClassContext

end AlgebraicGeometry.Scheme.DeRham
