/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.QuasiCompact

/-!
# Canonical sites for schemes

This module re-exports affine schemes, canonical Grothendieck topologies, and
quasi-compactness for objects of a site. The canonical topology is the finest topology
for which representable presheaves are sheaves. Quasi-compactness is expressed by finite
cover refinements for chosen covers and by finite covering families within covering sieves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
