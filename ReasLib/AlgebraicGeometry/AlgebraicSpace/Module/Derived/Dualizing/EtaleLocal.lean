/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian.EtaleChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SchemeEtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.EtaleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-! # Dualizing complexes on étale scheme charts

A derived module on a scheme chart is dualizing when its image on the small étale
site is isomorphic to the canonical pullback of a Zariski dualizing complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace DerivedQCoh

namespace isDualizingOnScheme

end isDualizingOnScheme

namespace forallEtaleScheme

end forallEtaleScheme

namespace existsSurjectiveEtaleScheme

end existsSurjectiveEtaleScheme

end DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace
