module

public import Mathlib

@[expose] public section

namespace LogRankConjecture

/-- A deterministic two-party communication protocol tree on domains `X` and `Y` with Boolean
output. At each internal step, either the first party sends one bit (`sendLeft`) or the second
party sends one bit (`sendRight`). -/
inductive Protocol (X Y : Type*) : Type _
  | leaf (b : Bool) : Protocol X Y
  | sendLeft (f : X → Bool) (next : Bool → Protocol X Y) : Protocol X Y
  | sendRight (g : Y → Bool) (next : Bool → Protocol X Y) : Protocol X Y

/-- Evaluates a deterministic communication protocol `P` on input `(x, y)`. -/
def Protocol.eval {X Y : Type*} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

/-- Worst-case number of bits exchanged (tree depth) in a deterministic protocol `P`. -/
def Protocol.depth {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic communication complexity $D(f)$ of $f : X \to Y \to \mathrm{Bool}$, defined as
the least depth of a protocol tree computing $f$. -/
noncomputable def detCommComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}

/-- Real $\{0, 1\}$-matrix $M_f$ associated with $f : X \to Y \to \mathrm{Bool}$. -/
def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

/--
**Lovett's root-rank bound** [Lo16]: there exists an absolute constant $C > 0$ such that every
finite two-party Boolean function $f$ satisfies
$$D(f) \le C \sqrt{\operatorname{rank}_{\mathbb{R}}(M_f)}
  \log_2 \operatorname{rank}_{\mathbb{R}}(M_f) + C.$$
-/
theorem lovett_root_rank_bound :
    ∃ C > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (detCommComplexity f : ℝ) ≤
        C * Real.sqrt (commMatrix f).rank * Real.logb 2 (commMatrix f).rank + C := by
  sorry

end LogRankConjecture
