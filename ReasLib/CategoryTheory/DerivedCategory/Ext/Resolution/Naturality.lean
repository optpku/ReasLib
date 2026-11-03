/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution.Computation

@[expose] public section

/-!
# Naturality of resolution Ext computations

This leaf records the pointwise source and target naturality of the canonical shift transports.
It deliberately does not choose a category of resolutions: the resolution structures in this
project carry a comparison map but no bundled morphism between two choices.  Such comparisons are
therefore expressed below by an explicit compatibility equation.
-/

open CategoryTheory ComplexShape DerivedCategory HomotopyCategory
open scoped DerivedExt

noncomputable section

universe w v u

namespace CochainComplex

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

local notation "KQ" => HomotopyCategory.quotient 𝒜 (up ℤ)

namespace IsKInjective

/-! ### Inverse K-injective Hom transport -/

end IsKInjective

namespace IsKProjective

/-! ### Inverse K-projective Hom transport -/

end IsKProjective

namespace Resolution

/-! ### Derived shift comparison -/

/-! ### Homotopy-category shift comparison -/

end Resolution

namespace InjectiveResolution

variable {Y : CochainComplex 𝒜 ℤ}

/-! ### Injective-resolution transports -/

end InjectiveResolution

namespace ProjectiveResolution

variable {X : CochainComplex 𝒜 ℤ}

/-! ### Projective-resolution transports -/

end ProjectiveResolution

end

end CochainComplex
