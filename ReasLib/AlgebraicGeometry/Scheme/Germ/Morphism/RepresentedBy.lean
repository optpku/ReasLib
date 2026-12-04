/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus.Etale

/-!
# Étale-local imports for representatives of scheme germ morphisms

This module collects tools for working with representatives of morphisms of scheme
germs. It re-exports the germ-side imports for étale morphisms together with
the theory of source loci and étale-local properties of scheme morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Germ.MorphismProperty

end AlgebraicGeometry.Scheme.Germ.MorphismProperty

namespace AlgebraicGeometry.IsEtaleLocalAtSourceAndTarget

open Scheme.Germ

end AlgebraicGeometry.IsEtaleLocalAtSourceAndTarget
