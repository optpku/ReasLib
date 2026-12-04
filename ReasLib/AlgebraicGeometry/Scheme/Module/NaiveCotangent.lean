/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent

/-!
# Naive cotangent complexes for scheme modules

This module brings the theory of module sheaves on schemes together with the
naive cotangent complex for morphisms of ringed spaces. It re-exports the
notation `NL[f]` for the complex and the degree-zero complex of relative
differentials used as the target of its augmentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
