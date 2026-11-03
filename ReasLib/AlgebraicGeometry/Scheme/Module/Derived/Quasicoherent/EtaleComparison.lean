/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.SmallEtale
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ZariskiComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Zariski.Flat
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Exact derived pullback to the small étale site

Exact pullback along the canonical étale-to-Zariski morphism induces an equivalence
between the full derived subcategories with quasi-coherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open AlgebraicGeometry.Scheme.SiteRestriction
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace DerivedQCoh

namespace zariskiEpsilonStar

end zariskiEpsilonStar

namespace zariskiEpsilonStar

end zariskiEpsilonStar

namespace epsilonStar

end epsilonStar

end DerivedQCoh

end AlgebraicGeometry.Scheme
