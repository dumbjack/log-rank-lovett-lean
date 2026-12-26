module

public import Mathlib
import Solution.Protocol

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

private def ofCommTree {X Y : Type*} : ProtocolBuilder.CommTree X Y → Protocol X Y
  | .leaf b => .leaf b
  | .sendLeft f next => .sendLeft f fun b => ofCommTree (next b)
  | .sendRight g next => .sendRight g fun b => ofCommTree (next b)

private lemma eval_ofCommTree {X Y : Type*} (T : ProtocolBuilder.CommTree X Y) :
    (ofCommTree T).eval = T.eval := by
  funext x y
  induction T with
  | leaf _ => rfl
  | sendLeft f next ih => exact ih (f x)
  | sendRight g next ih => exact ih (g y)

private lemma depth_ofCommTree {X Y : Type*} (T : ProtocolBuilder.CommTree X Y) :
    (ofCommTree T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | sendLeft _ _ ih => simp only [ofCommTree, Protocol.depth, ProtocolBuilder.CommTree.depth, ih false, ih true]
  | sendRight _ _ ih => simp only [ofCommTree, Protocol.depth, ProtocolBuilder.CommTree.depth, ih false, ih true]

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
  refine ⟨1220, by norm_num, ?_⟩
  intro X Y _ _ f
  set r := (commMatrix f).rank
  have hmat_eq : ProtocolBuilder.boolMat f = commMatrix f := rfl
  obtain ⟨P, hPeval, hPleaves⟩ :=
    ProtocolBuilder.exists_commTree_leaves_bound r X Y f (by rw [hmat_eq])
  obtain ⟨Q, hQeval, hQdepth⟩ := ProtocolBuilder.balance_commTree P
  have hdet_le : detCommComplexity f ≤ Q.depth := by
    refine Nat.sInf_le ?_
    refine ⟨ofCommTree Q, ?_, ?_⟩
    · rw [eval_ofCommTree, hQeval, hPeval]
    · rw [depth_ofCommTree]
  have hdet_leR : (detCommComplexity f : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) :=
    le_trans (by exact_mod_cast hdet_le) hQdepth
  have hP_pos : (0 : ℝ) < (P.leaves : ℝ) := by
    have := P.leaves_pos; positivity
  by_cases hr1 : r ≤ 1
  · have hleaves_le16 : (P.leaves : ℝ) ≤ 16 := by
      have hB : ProtocolBuilder.leafBound r = 3 := by
        simp [ProtocolBuilder.leafBound, hr1]
      rw [hB] at hPleaves
      have hrR : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      linarith
    have hlog_le4 : Real.logb 2 (P.leaves : ℝ) ≤ 4 := by
      calc Real.logb 2 (P.leaves : ℝ)
          ≤ Real.logb 2 (2 ^ 4 : ℝ) := Real.logb_le_logb_of_le (by norm_num) hP_pos (by linarith)
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlogr0 : Real.logb 2 (r : ℝ) = 0 := by
      interval_cases r <;> simp
    rw [hlogr0]
    linarith
  · have hr2 : 2 ≤ r := by omega
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge1 : 1 ≤ Real.logb 2 (r : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hrR
    have hsqrtr_ge1 : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsr_ge1 : 1 ≤ Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by nlinarith
    have hB : ProtocolBuilder.leafBound r =
        3 * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
      simp [ProtocolBuilder.leafBound, hr1]
    rw [hB] at hPleaves
    have hleaves_le : (P.leaves : ℝ) ≤
        (16 * (r : ℝ)) * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
      have h1 : (1 + 2 * (r : ℝ)) * 3 ≤ 16 * (r : ℝ) := by linarith
      calc (P.leaves : ℝ)
          ≤ ((1 + 2 * (r : ℝ)) * 3) * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
            linarith [hPleaves]
        _ ≤ (16 * (r : ℝ)) * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    have hlog_le : Real.logb 2 (P.leaves : ℝ) ≤
        305 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by
      calc Real.logb 2 (P.leaves : ℝ)
          ≤ Real.logb 2 ((16 * (r : ℝ)) * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num) hP_pos hleaves_le
        _ = Real.logb 2 (16 * (r : ℝ)) +
            Real.logb 2 ((2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) :=
            Real.logb_mul (by positivity) (by positivity)
        _ = (Real.logb 2 (2 ^ 4 : ℝ) + Real.logb 2 (r : ℝ)) +
            (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.logb_mul (by norm_num) (by linarith),
              Real.logb_rpow (by norm_num) (by norm_num)]
        _ = 4 + Real.logb 2 (r : ℝ) + 300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ 305 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by nlinarith
    linarith

end LogRankConjecture
