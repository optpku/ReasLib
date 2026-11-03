/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Comparison

/-!
# Ringed total localization of a simplicial family

The ambient sheaf of rings restricts to the total localization and its fibers.
The augmentation and fiber inclusions carry their canonical coefficient maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite    
       overMap)

-- Local declaration justification (metaprogramming implementation): Export this
-- private proof law for the Prop-valued fields of an exposed construction.

-- Local declaration justification (metaprogramming implementation): Export this
-- private proof law for the Prop-valued fields of an exposed construction.

-- Local declaration justification (metaprogramming implementation): The exposed
-- isomorphism uses private inverse-law proofs only in its Prop-valued fields.

end RingedSite.Localization.AtSimplicialSR
