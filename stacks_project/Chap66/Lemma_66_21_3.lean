/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Functoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SchemeComparison
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open Scheme.Etale

noncomputable section

/- Lemma 66.21.3 (1): let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic
spaces over `S`. Then there is a canonical map `f^♯ : f_small⁻¹ 𝒪_Y ⟶ 𝒪_X` such that
`(f_small, f^♯)` is a morphism of small étale ringed topoi. This is
`ringedToposHom f : RingedSite.ToposHom (ringedSite X) (ringedSite Y)`, with
`f_small = (ringedToposHom f).toTopos` and `f^♯ = (ringedToposHom f).structureMap`.
The inverse-image map `f^♯` is the mate of the direct-image map `structureSheafMap f`,
whose component at `V` is `structureSheafMap_app f`. -/

/- Lemma 66.21.3 (2): the canonical morphism of small étale ringed topoi is compatible
with composition. -/

/- Lemma 66.21.3 (3): for a scheme morphism over the base, the transported direct-image
structure map agrees with the scheme small étale structure map of Descent, Remark 35.8.4.
This direct-image map is the mate of the inverse-image structure map `f^♯`. -/

/- Lemma 66.21.3 (3): the scheme comparison identifies the transported structure map
with pullback of global sections along the fibre-product projection. -/

