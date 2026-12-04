module

public import ReasLib.Analysis.Convex.FunctionClosure

@[expose] public section

/-- The concave closure is the negative of the convex closure of the negated function. -/
noncomputable def concaveClosure {n : ℕ} (g : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fun x ↦ -(convexFunctionClosure (fun z ↦ -g z) x)

/-- An extended-real-valued function on `ℝ^n` is concave when its negative is convex. -/
def ConcaveFunction {n : ℕ} (g : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunction (fun x ↦ - g x)

/-- An extended-real-valued function on `ℝ^n` is closed and concave when its negative is a
closed convex function. -/
def ClosedConcaveFunction {n : ℕ} (g : (Fin n → ℝ) → EReal) : Prop :=
  ERealFunction.ClosedConvexFunction (fun x ↦ - g x)
