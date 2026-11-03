/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent] [ℱ.IsFiniteType]

/- Lemma 29.5.4 (1): The affine annihilators of `ℱ` define its smallest closed subscheme,
and `ℱ` is the pushforward of a quasicoherent module from a closed subscheme exactly when
that subscheme contains this canonical one. -/

/- Lemma 29.5.4 (2): The ordinary support of `ℱ` is the underlying closed set of its
scheme-theoretic support. -/

/- Lemma 29.5.4 (3): The module `ℱ` descends to a finite-type quasicoherent module of full
support on its scheme-theoretic support. -/

variable (𝒢 𝒢' : (schemeTheoreticSupport ℱ).subscheme.Modules)
  [𝒢.IsQuasicoherent] [𝒢'.IsQuasicoherent]
  (e : (Scheme.Modules.pushforward (schemeTheoreticSupport ℱ).subschemeι).obj 𝒢 ≅ ℱ)
  (e' : (Scheme.Modules.pushforward (schemeTheoreticSupport ℱ).subschemeι).obj 𝒢' ≅ ℱ)

/- Lemma 29.5.4 (4): Two quasicoherent descents of `ℱ` to its scheme-theoretic support are
uniquely isomorphic compatibly with their chosen pushforward identifications. -/

end AlgebraicGeometry.Scheme.Modules
