/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth

/-!
# Formally étale and formally smooth morphisms

This module re-exports formal étaleness and formal smoothness for scheme morphisms.
Both properties are expressed through the induced maps on coordinate rings of
compatible affine opens. For morphisms between affine schemes, formal étaleness
can be checked on the map of global sections.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

namespace FormallyEtale

end FormallyEtale

end AlgebraicGeometry
