/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Properties

/-!
# Weakly étale morphisms and universal homeomorphisms

This module re-exports the theory of weakly étale morphisms and the material on
universal homeomorphisms, whose underlying maps are homeomorphisms after every
base change. It also exposes the criterion that a flat monomorphism locally
of finite presentation is an open immersion.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.WeaklyEtale

end AlgebraicGeometry.WeaklyEtale
