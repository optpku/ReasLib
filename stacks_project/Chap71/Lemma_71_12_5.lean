/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.DegreeOneGenerated

/-!
# Lemma 71.12.5

Eventual surjectivity of a map of quasi-coherent graded `𝒪_X`-algebras together with
degree-one generation of the source makes the induced relative projective-spectrum map
a closed immersion from the full source, with isomorphic twist comparisons.

Invertibility of the canonical open inclusion expresses the full-domain assertion
independently of the chosen presentation of the open subspace. The first two
conclusions already follow from eventual surjectivity alone.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProjMap

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Lemma 71.12.5 (1)
The natural domain is the full source: its canonical open inclusion is invertible.
-/

/- Lemma 71.12.5 (2)
The canonical full-source morphism is a closed immersion.
-/

/- Lemma 71.12.5 (3)
Under degree-one generation, every integral-twist comparison on the full source
is an isomorphism.
-/

end AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
