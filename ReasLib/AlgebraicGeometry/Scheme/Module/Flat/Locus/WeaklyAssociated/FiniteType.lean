/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.WeaklyAssociated
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Relative

/-!
# Flat loci for finite-type modules over locally finite-type morphisms

For a finite-type quasicoherent module over a locally finite-type morphism, local finiteness
of the weakly associated points of the base makes its relative flatness locus open. On this
locus, the module is flat and finitely presented relative to the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IsFiniteType

end IsFiniteType

end AlgebraicGeometry.Scheme.Modules
