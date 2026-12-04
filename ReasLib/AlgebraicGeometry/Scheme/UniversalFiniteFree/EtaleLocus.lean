/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.UniversalFiniteFree.SyntomicLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TargetLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The étale locus of the universal finite free family

This module collects the universal finite free algebra and syntomic morphism
setup together with étale morphisms and the target-locus construction. For
étaleness, the construction takes the supremum of the target opens over which
the restricted morphism is étale.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace UniversalFiniteFreeAlgebra

end UniversalFiniteFreeAlgebra
