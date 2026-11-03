/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.TopologyComparison
public import stacks_project.Chap96.Lemma_96_8_1_RingedSite

/-!
# Associated-site comparison of module presheaves

A presheaf of `𝒪_𝒳`-modules on a category fibred in groupoids may be viewed
on each associated ringed site `(𝒳_τ, 𝒪_𝒳)` by identity-on-Γ restriction of
scalars. Quasi-coherence in the sense of `SheafOfModules.IsQuasicoherent` is
then a property of that transported sheaf.
-/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.GroupoidsOver

universe u

