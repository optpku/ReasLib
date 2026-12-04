/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Slicing.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Quasi-finiteness and dimension for groupoid scheme slicing

This module re-exports the dimension and fibre-restriction tools used for slicing groupoid
schemes, along with the pointwise and global notions of quasi-finiteness for scheme morphisms.
The global condition combines finite type with local quasi-finiteness. The pointwise
condition has a characterization on compatible affine neighbourhoods.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

open Scheme.Hom

end AlgebraicGeometry.GroupoidScheme
