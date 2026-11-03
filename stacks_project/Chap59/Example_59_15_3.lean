/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Affine
import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.AffinePlane
import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Comparison
import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.StalkSpectrum
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u

/- Example 59.15.3 (1): every Zariski open covering of a scheme is an fpqc
covering family. -/

/- Example 59.15.3 (2): a singleton affine spectrum family is fpqc exactly
when the corresponding ring map is faithfully flat. -/

/- Example 59.15.3 (3): a flat, surjective, quasi-compact morphism gives a
singleton fpqc covering family. -/

/- Example 59.15.3 (4): the stalk-spectrum coproduct morphism for affine
one-space over a field is flat. -/

/- Example 59.15.3 (5): the stalk-spectrum coproduct morphism for affine
one-space over a field is surjective. -/

/- Example 59.15.3 (6): this stalk-spectrum coproduct morphism is not
quasi-compact. -/

/- Example 59.15.3 (7): its singleton family is not fpqc despite flatness and
surjectivity. -/

/- Example 59.15.3 (8): adjoining the formal power-series spectrum to the two
standard affine-plane opens gives an fpqc covering family. -/

/- Example 59.15.3 (9): adjoining the origin stalk spectrum to the two
standard affine-plane opens gives an fpqc covering family. -/

