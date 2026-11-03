/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyTopologicallyRingedSpace
public import ReasLib.AlgebraicGeometry.FormalSpectrum.StructureSheaf
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Formal schemes

Formal schemes are locally topologically ringed spaces locally isomorphic to formal spectra
of admissible topological rings. Their morphisms are local morphisms of the underlying spaces.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory TopCat Topology TopologicalSpace

namespace AlgebraicGeometry

namespace FormalScheme

end FormalScheme

end AlgebraicGeometry
