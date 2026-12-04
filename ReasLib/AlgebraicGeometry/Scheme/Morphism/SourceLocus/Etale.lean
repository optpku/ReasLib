/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

/-!
# Source loci and étale locality

This module re-exports the construction of a source locus as the union of the opens on
which a morphism has a given property. It also re-exports the framework for properties
that can be checked in étale neighborhoods on both source and target, and the definition
of étaleness at a point via the induced ring map on compatible affine neighborhoods.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace CategoryTheory.MorphismProperty

end CategoryTheory.MorphismProperty
