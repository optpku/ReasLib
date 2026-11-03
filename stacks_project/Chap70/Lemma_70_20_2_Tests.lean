/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed.FinitePresentation

/-!
# Finite-presentation and étale affine-space tests for closed morphisms

The relative affine-space construction and closedness testing predicates are
provided by their mathematical owners. These checks preserve the chapter API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.affineSpaceOver :
  ∀ {S : Scheme.{u}} (V : Over S) (n : ℕ),
    Over S)

namespace affineSpaceOver

#check (AlgebraicGeometry.AlgebraicSpace.affineSpaceOver.proj :
  ∀ {S : Scheme.{u}} (V : Over S) (n : ℕ),
    affineSpaceOver V n ⟶ V)

end affineSpaceOver

namespace affineSpaceOver

end affineSpaceOver

namespace Closed

end Closed

namespace Closed

end Closed

namespace Closed.forallLocallyOfFinitePresentation

end Closed.forallLocallyOfFinitePresentation

namespace Closed.forallLocallyOfFinitePresentation

end Closed.forallLocallyOfFinitePresentation

namespace Closed.forallLocallyOfFinitePresentation

end Closed.forallLocallyOfFinitePresentation

namespace Closed

end Closed

namespace Closed

end Closed

namespace Closed.existsEtaleAffineSpace

end Closed.existsEtaleAffineSpace

namespace Closed.existsEtaleAffineSpace

end Closed.existsEtaleAffineSpace

end AlgebraicGeometry.AlgebraicSpace
