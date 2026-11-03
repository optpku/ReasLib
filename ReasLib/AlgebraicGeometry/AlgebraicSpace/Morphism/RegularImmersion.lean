/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal

/-!
# Regular immersions of algebraic spaces

A representable morphism of algebraic spaces over a scheme `S` is a
Koszul-regular, `H₁`-regular, or quasi-regular immersion when the
corresponding scheme-morphism property is étale local on the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsKoszulRegularImmersion

end IsKoszulRegularImmersion

namespace IsH1RegularImmersion

end IsH1RegularImmersion

namespace IsQuasiRegularImmersion

end IsQuasiRegularImmersion

end AlgebraicGeometry.AlgebraicSpace
