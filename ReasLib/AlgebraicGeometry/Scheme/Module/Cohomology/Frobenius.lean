/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Etale

/-!
# Imports for Frobenius and scheme cohomology

This module brings together the Frobenius interfaces for étale morphisms
and derived base change for scheme modules. The base-change import
provides derived global sections over an affine base and the canonical
comparison from derived extension of scalars to derived global sections
after affine base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
