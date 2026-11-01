module

public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Convex.StrongDualSubdifferential

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of extended-real-valued functions on a real normed space, together with a
positive common bound `L` such that each component is proper, lower semicontinuous, and convex,
and every continuous-dual subgradient at a point of `C` has norm at most `L`. -/
structure IncrementalProjectedSubgradientAssumptions {m : ℕ}
    (f : Fin m → E → EReal) (C : Set E) where
  L : ℝ
  L_pos : 0 < L
  proper (i : Fin m) : IsProperExtendedRealFunction (f i)
  closed (i : Fin m) : LowerSemicontinuous (f i)
  convex (i : Fin m) : is_convex_function (f i)
  norm_le {i : Fin m} {x : E} {g : StrongDual ℝ E}
      (hx : x ∈ C) (hg : g ∈ strongDualSubdifferential (f i) x) : ‖g‖ ≤ L

/-- The common bound constant carried by an incremental projected subgradient assumption
package. -/
def IncrementalProjectedSubgradientAssumptions.bound {m : ℕ} {f : Fin m → E → EReal} {C : Set E}
    (h : IncrementalProjectedSubgradientAssumptions f C) : ℝ :=
  h.L
