/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedGlobalSections
import StacksCheckRecall

/-!
# Lemma 85.18.3

Let `C` be a site with equalizers and fibre products, let `O_C` be a sheaf of
rings, and let `K` be a hypercovering. For every `E` in `D(O_C)` there is a
canonical isomorphism `RΓ(C, E) ≅ RΓ((C / K)_total, La^* E)` in `D(Ab)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]
variable [UnivLE.{u, w}]

/- Lemma 85.18.3: Let `C` be a site with equalizers and fibre products. Let `O_C`
be a sheaf of rings. Let `K` be a hypercovering. For `E ∈ D(O_C)` the canonical map
`RΓ(C, E) ⟶ RΓ((C / K)_total, La^* E)` is an isomorphism. -/

end RingedSite.Localization.AtSimplicialSR
