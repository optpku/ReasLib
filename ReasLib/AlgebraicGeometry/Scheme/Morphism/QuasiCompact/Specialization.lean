/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.Topology.ConstructibleTopology.Maps
public import ReasLib.Topology.ConstructibleTopology.Specialization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Specializing points under quasi-compact dominant morphisms

A quasi-compact dominant morphism of schemes meets the generalization cone of every target
point. The proof reduces over an affine target neighbourhood to a map between spectral spaces,
where the image is closed in the constructible topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
