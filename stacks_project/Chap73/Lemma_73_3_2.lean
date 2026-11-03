/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover

open CategoryTheory AlgebraicGeometry Limits

/-!
# Stability of Zariski covering families of algebraic spaces

Zariski covering families of algebraic spaces are stable under singleton
isomorphisms, indexed composition, and base change.
-/

universe u v w

/- Lemma 73.3.2 (1)

If `X' ⟶ X` is an isomorphism of algebraic spaces over `S`, then the singleton
family `{X' ⟶ X}` is a Zariski covering of `X`. -/

/- Lemma 73.3.2 (2)

If `{Xᵢ ⟶ X}` is a Zariski covering and each `{Xᵢⱼ ⟶ Xᵢ}` is a Zariski
covering, then the composite family `{Xᵢⱼ ⟶ X}` is a Zariski covering. -/

/- Lemma 73.3.2 (3)

If `{Xᵢ ⟶ X}` is a Zariski covering and `X' ⟶ X` is a morphism of algebraic
spaces, then `{X' ×_X Xᵢ ⟶ X'}` is a Zariski covering. -/

