/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.StalkMap

/-!
# Scheme germ stalk maps and flatness

This module re-exports flatness of ring homomorphisms and the scheme germ APIs for étaleness and
stalk maps. A representative of a scheme germ morphism induces a map from the stalk at the target
point to the stalk at the source point.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Germ.MorphismProperty

end AlgebraicGeometry.Scheme.Germ.MorphismProperty
