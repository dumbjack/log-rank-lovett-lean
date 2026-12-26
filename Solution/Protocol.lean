module

public import Solution.MonochromaticRect

@[expose] public section

/-!
# Communication Protocols from Large Monochromatic Rectangles

This module proves:
1. **Row/Column Deduplication**: A Boolean matrix of rank `r` has at most `2^r` distinct rows
   and at most `2^r` distinct columns.
2. **Monochromatic Subrectangle Rank-Nullity**: If `A × B` is monochromatic for `f`, then
   `rank(M_f|_{A × Y}) + rank(M_f|_{X × B}) ≤ rank(M_f) + 1`.
3. **Nisan–Wigderson (1995) Leaf-Count Protocol**: Any `f : X → Y → Bool` with `r = rank(M_f) ≥ 2`
   has a deterministic communication tree with at most `(1 + 2r) * 3 * 2^(300 * √r * log₂ r)` leaves.
4. **Spira's Tree Balancing Lemma**: Any communication tree with `L` leaves can be rebalanced to
   an equivalent tree of depth at most `4 * log₂ L`.
-/

namespace LogRankConjecture.ProtocolBuilder

open scoped BigOperators Matrix

/-- Internal deterministic communication tree, isomorphic to `LogRankConjecture.Protocol`. -/
inductive CommTree (X Y : Type*) : Type _
  | leaf (b : Bool) : CommTree X Y
  | sendLeft (f : X → Bool) (next : Bool → CommTree X Y) : CommTree X Y
  | sendRight (g : Y → Bool) (next : Bool → CommTree X Y) : CommTree X Y

/-- Evaluate a `CommTree` on `(x, y)`. -/
def CommTree.eval {X Y : Type*} : CommTree X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

/-- Depth (communication cost) of a `CommTree`. -/
def CommTree.depth {X Y : Type*} : CommTree X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

/-- Number of leaves of a `CommTree`. -/
def CommTree.leaves {X Y : Type*} : CommTree X Y → ℕ
  | .leaf _ => 1
  | .sendLeft _ next => (next false).leaves + (next true).leaves
  | .sendRight _ next => (next false).leaves + (next true).leaves

lemma CommTree.leaves_pos {X Y : Type*} (P : CommTree X Y) : 1 ≤ P.leaves := by
  induction P with
  | leaf _ => exact le_refl 1
  | sendLeft _ _ ih =>
    simp only [CommTree.leaves]
    have h1 := ih false
    omega
  | sendRight _ _ ih =>
    simp only [CommTree.leaves]
    have h1 := ih false
    omega

/-- Pull back a `CommTree` along maps `φ : X → X'` and `ψ : Y → Y'`. -/
def CommTree.comap {X Y X' Y' : Type*} (φ : X → X') (ψ : Y → Y') :
    CommTree X' Y' → CommTree X Y
  | .leaf b => .leaf b
  | .sendLeft f next => .sendLeft (f ∘ φ) fun b => (next b).comap φ ψ
  | .sendRight g next => .sendRight (g ∘ ψ) fun b => (next b).comap φ ψ

lemma CommTree.eval_comap {X Y X' Y' : Type*} (φ : X → X') (ψ : Y → Y')
    (P : CommTree X' Y') (x : X) (y : Y) :
    (P.comap φ ψ).eval x y = P.eval (φ x) (ψ y) := by
  induction P with
  | leaf _ => rfl
  | sendLeft _ _ ih => exact ih _
  | sendRight _ _ ih => exact ih _

lemma CommTree.leaves_comap {X Y X' Y' : Type*} (φ : X → X') (ψ : Y → Y')
    (P : CommTree X' Y') :
    (P.comap φ ψ).leaves = P.leaves := by
  induction P with
  | leaf _ => rfl
  | sendLeft _ _ ih => simp only [CommTree.comap, CommTree.leaves, ih false, ih true]
  | sendRight _ _ ih => simp only [CommTree.comap, CommTree.leaves, ih false, ih true]

/-- The `{0, 1}` communication matrix of a Boolean function `f : X → Y → Bool`. -/
def boolMat {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then 1 else 0

/-! ### Part 1: Spira's Tree Balancing Lemma -/

/-- Structural balanced-split lemma for `CommTree`: if `2 ≤ L` and `2 * L < 3 * P.leaves`,
there is a subtree `S` with `L ≤ 3 * S.leaves ≤ 2 * L` and a residual tree `P'` with
`P'.leaves + S.leaves = P.leaves` agreeing with `P` outside the rectangle `{pX ∧ pY}`. -/
lemma exists_balanced_split {X Y : Type*} (P : CommTree X Y) (L : ℕ)
    (hL : 2 ≤ L) (hP : 2 * L < 3 * P.leaves) :
    ∃ (pX : X → Bool) (pY : Y → Bool) (S P' : CommTree X Y),
      L ≤ 3 * S.leaves ∧ 3 * S.leaves ≤ 2 * L ∧
      P'.leaves + S.leaves = P.leaves ∧
      (∀ x y, pX x = true → pY y = true → S.eval x y = P.eval x y) ∧
      (∀ x y, ¬ (pX x = true ∧ pY y = true) → P'.eval x y = P.eval x y) := by
  induction P with
  | leaf b =>
    simp only [CommTree.leaves] at hP
    omega
  | sendLeft f next ih =>
    simp only [CommTree.leaves] at hP
    let b_big : Bool := if (next false).leaves ≤ (next true).leaves then true else false
    have hsum : (next (!b_big)).leaves + (next b_big).leaves = (next false).leaves + (next true).leaves := by
      simp only [b_big]; split_ifs <;> simp [add_comm]
    have hbig : (next (!b_big)).leaves ≤ (next b_big).leaves := by
      simp only [b_big]; split_ifs with h
      · exact h
      · simp only [Bool.not_false]; omega
    have h3big : L ≤ 3 * (next b_big).leaves := by omega
    by_cases hle : 3 * (next b_big).leaves ≤ 2 * L
    · refine ⟨fun x => decide (f x = b_big), fun _ => true, next b_big, next (!b_big),
        h3big, hle, hsum, ?_, ?_⟩
      · intro x y hx _
        have hfx : f x = b_big := decide_eq_true_eq.mp hx
        simp [CommTree.eval, hfx]
      · intro x y hnot
        have hfx : f x ≠ b_big := fun h => hnot ⟨decide_eq_true_eq.mpr h, rfl⟩
        have hfx' : f x = !b_big := by cases hb : b_big <;> cases hf : f x <;> simp_all
        simp [CommTree.eval, hfx']
    · have hgt : 2 * L < 3 * (next b_big).leaves := by omega
      obtain ⟨pX₁, pY₁, S, Q', hS1, hS2, hQ_leaves, hSeval, hQeval⟩ := ih b_big hgt
      refine ⟨fun x => decide (f x = b_big) && pX₁ x, pY₁, S,
        .sendLeft f (fun b => if b = b_big then Q' else next b),
        hS1, hS2, ?_, ?_, ?_⟩
      · simp only [CommTree.leaves]
        cases hb : b_big
        · simp only [↓reduceIte, Bool.true_eq_false]
          simp only [hb] at hQ_leaves
          omega
        · simp only [↓reduceIte, Bool.false_eq_true]
          simp only [hb] at hQ_leaves
          omega
      · intro x y hx hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        simp only [CommTree.eval, hx.1]
        exact hSeval x y hx.2 hy
      · intro x y hnot
        simp only [CommTree.eval]
        by_cases hfx : f x = b_big
        · simp only [hfx, ↓reduceIte]
          apply hQeval x y
          intro ⟨hx1, hy1⟩
          exact hnot ⟨by simp [hfx, hx1], hy1⟩
        · simp only [hfx, ↓reduceIte]
  | sendRight g next ih =>
    simp only [CommTree.leaves] at hP
    let b_big : Bool := if (next false).leaves ≤ (next true).leaves then true else false
    have hsum : (next (!b_big)).leaves + (next b_big).leaves = (next false).leaves + (next true).leaves := by
      simp only [b_big]; split_ifs <;> simp [add_comm]
    have hbig : (next (!b_big)).leaves ≤ (next b_big).leaves := by
      simp only [b_big]; split_ifs with h
      · exact h
      · simp only [Bool.not_false]; omega
    have h3big : L ≤ 3 * (next b_big).leaves := by omega
    by_cases hle : 3 * (next b_big).leaves ≤ 2 * L
    · refine ⟨fun _ => true, fun y => decide (g y = b_big), next b_big, next (!b_big),
        h3big, hle, hsum, ?_, ?_⟩
      · intro x y _ hy
        have hgy : g y = b_big := decide_eq_true_eq.mp hy
        simp [CommTree.eval, hgy]
      · intro x y hnot
        have hgy : g y ≠ b_big := fun h => hnot ⟨rfl, decide_eq_true_eq.mpr h⟩
        have hgy' : g y = !b_big := by cases hb : b_big <;> cases hg : g y <;> simp_all
        simp [CommTree.eval, hgy']
    · have hgt : 2 * L < 3 * (next b_big).leaves := by omega
      obtain ⟨pX₁, pY₁, S, Q', hS1, hS2, hQ_leaves, hSeval, hQeval⟩ := ih b_big hgt
      refine ⟨pX₁, fun y => decide (g y = b_big) && pY₁ y, S,
        .sendRight g (fun b => if b = b_big then Q' else next b),
        hS1, hS2, ?_, ?_, ?_⟩
      · simp only [CommTree.leaves]
        cases hb : b_big
        · simp only [↓reduceIte, Bool.true_eq_false]
          simp only [hb] at hQ_leaves
          omega
        · simp only [↓reduceIte, Bool.false_eq_true]
          simp only [hb] at hQ_leaves
          omega
      · intro x y hx hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
        simp only [CommTree.eval, hy.1]
        exact hSeval x y hx hy.2
      · intro x y hnot
        simp only [CommTree.eval]
        by_cases hgy : g y = b_big
        · simp only [hgy, ↓reduceIte]
          apply hQeval x y
          intro ⟨hx1, hy1⟩
          exact hnot ⟨hx1, by simp [hgy, hy1]⟩
        · simp only [hgy, ↓reduceIte]

/-- **Spira's Tree Balancing Lemma**: Any `CommTree` `P` can be rebalanced to an equivalent
`CommTree` `Q` with `Q.depth ≤ 4 * log₂(P.leaves)`. -/
theorem balance_commTree {X Y : Type*} (P : CommTree X Y) :
    ∃ Q : CommTree X Y, Q.eval = P.eval ∧ (Q.depth : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) := by
  -- Strong induction on P.leaves.
  suffices h : ∀ n : ℕ, ∀ P : CommTree X Y, P.leaves ≤ n →
      ∃ Q : CommTree X Y, Q.eval = P.eval ∧ (Q.depth : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) from
    h P.leaves P (le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hPn
    by_cases h1 : P.leaves ≤ 1
    · cases P with
      | leaf b =>
        refine ⟨.leaf b, rfl, ?_⟩
        simp [CommTree.depth, CommTree.leaves]
      | sendLeft _ next =>
        simp only [CommTree.leaves] at h1
        have := (next false).leaves_pos
        have := (next true).leaves_pos
        omega
      | sendRight _ next =>
        simp only [CommTree.leaves] at h1
        have := (next false).leaves_pos
        have := (next true).leaves_pos
        omega
    · have hL2 : 2 ≤ P.leaves := by omega
      obtain ⟨pX, pY, S, P', hS1, hS2, hsum, hSeval, hP'eval⟩ :=
        exists_balanced_split P P.leaves hL2 (by omega)
      have hS_lt : S.leaves < n := by omega
      have hP'_le : 3 * P'.leaves ≤ 2 * P.leaves := by omega
      have hP'_lt : P'.leaves < n := by omega
      obtain ⟨QS, hQSeval, hQSdepth⟩ := ih S.leaves hS_lt S (le_refl _)
      obtain ⟨QP', hQP'eval, hQP'depth⟩ := ih P'.leaves hP'_lt P' (le_refl _)
      let Q : CommTree X Y :=
        .sendLeft pX fun bx =>
          .sendRight pY fun by_ =>
            if bx && by_ then QS else QP'
      refine ⟨Q, ?_, ?_⟩
      · funext x y
        simp only [Q, CommTree.eval]
        cases hpx : pX x <;> cases hpy : pY y <;> simp only [Bool.and_self, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · rw [hQP'eval]; exact hP'eval x y (by simp [hpx])
        · rw [hQP'eval]; exact hP'eval x y (by simp [hpx])
        · rw [hQP'eval]; exact hP'eval x y (by simp [hpy])
        · rw [hQSeval]; exact hSeval x y hpx hpy
      · have hQdepth : Q.depth ≤ 2 + max QS.depth QP'.depth := by
          simp only [Q, CommTree.depth, Bool.and_self, Bool.false_and, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          omega
        -- Bound 2 + 4 * log₂(2/3 * L) ≤ 4 * log₂(L).
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hstep : ∀ k : ℕ, 1 ≤ k → 3 * k ≤ 2 * P.leaves →
            2 + 4 * Real.logb 2 (k : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) := by
          intro k hk1 hk2
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hL_pos : (0 : ℝ) < (P.leaves : ℝ) := by positivity
          have hle : (k : ℝ) ≤ (2 / 3 : ℝ) * (P.leaves : ℝ) := by
            have : (3 : ℝ) * (k : ℝ) ≤ 2 * (P.leaves : ℝ) := by exact_mod_cast hk2
            linarith
          have hlog_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((2 / 3 : ℝ) * (P.leaves : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hk_pos hle
          rw [Real.logb_mul (by norm_num) (ne_of_gt hL_pos)] at hlog_le
          -- Show 2 + 4 * logb 2 (2/3) ≤ 0, i.e., 2 ≤ 4 * logb 2 (3/2), since (3/2)^2 = 9/4 > 2.
          have h23 : 2 + 4 * Real.logb 2 (2 / 3 : ℝ) ≤ 0 := by
            rw [Real.logb, Real.log_div (by norm_num) (by norm_num)]
            have h94 : Real.log 2 ≤ 2 * (Real.log 3 - Real.log 2) := by
              have h1 : Real.log (2 : ℝ) ≤ Real.log ((3 / 2 : ℝ) ^ 2) :=
                Real.log_le_log (by norm_num) (by norm_num)
              rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at h1
              norm_num at h1
              linarith
            have hdiv_le : 2 + 4 * ((Real.log 2 - Real.log 3) / Real.log 2) =
                (2 * Real.log 2 + 4 * (Real.log 2 - Real.log 3)) / Real.log 2 := by
              field_simp [ne_of_gt hlog2_pos]
            rw [hdiv_le]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hlog2_pos)
          linarith
        have hQS_bound : (2 : ℝ) + (QS.depth : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) :=
          le_trans (by linarith) (hstep S.leaves S.leaves_pos hS2)
        have hQP'_bound : (2 : ℝ) + (QP'.depth : ℝ) ≤ 4 * Real.logb 2 (P.leaves : ℝ) :=
          le_trans (by linarith) (hstep P'.leaves P'.leaves_pos hP'_le)
        have hQdepthR : (Q.depth : ℝ) ≤ 2 + max (QS.depth : ℝ) (QP'.depth : ℝ) := by
          have : (Q.depth : ℝ) ≤ (2 + max QS.depth QP'.depth : ℕ) := by exact_mod_cast hQdepth
          push_cast at this
          exact this
        rcases le_total (QS.depth : ℝ) (QP'.depth : ℝ) with hle | hle
        · rw [max_eq_right hle] at hQdepthR; linarith
        · rw [max_eq_left hle] at hQdepthR; linarith

/-! ### Part 2: Row/Column Deduplication and Rank-Nullity -/

/-- A `{0, 1}` matrix of rank `r` has at most `2^r` distinct rows. -/
lemma card_distinct_rows_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    (Finset.univ.image (fun x : X => f x)).card ≤ 2 ^ (boolMat f).rank := by
  classical
  -- Pick a spanning subset J ⊆ Finset.univ of columns of boolMat f of size ≤ rank.
  -- Equivalently, a spanning subset of rows of (boolMat f)ᵀ of size ≤ rank.
  obtain ⟨J, _, hJ_card, hJ_span⟩ :=
    MonochromaticRect.exists_spanning_rows (boolMat f)ᵀ Finset.univ Finset.univ
  rw [Matrix.rank_transpose] at hJ_card
  -- Map each distinct row r : Y → Bool to its restriction to J : J → Bool.
  let restrictJ : (Y → Bool) → (J → Bool) := fun r j => r j.1
  have hinj : Set.InjOn restrictJ (Finset.univ.image (fun x : X => f x) : Set (Y → Bool)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hr₁ hr₂
    obtain ⟨x₁, rfl⟩ := hr₁
    obtain ⟨x₂, rfl⟩ := hr₂
    funext y
    -- Column y of boolMat f is in the span of columns {j | j ∈ J}.
    have hy_span := hJ_span y (Finset.mem_univ y)
    -- Every column j ∈ J agrees at x₁ and x₂ because restrictJ (f x₁) = restrictJ (f x₂).
    have hagree : ∀ v ∈ Submodule.span ℝ ((fun (j : Y) (x : (Finset.univ : Finset X)) =>
        (boolMat f)ᵀ j x.1) '' (J : Set Y)),
        v ⟨x₁, Finset.mem_univ x₁⟩ = v ⟨x₂, Finset.mem_univ x₂⟩ := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩
        have hfj : f x₁ j = f x₂ j := congr_fun heq ⟨j, hj⟩
        dsimp only
        simp [boolMat, hfj]
      · rfl
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have hmat_eq := hagree _ hy_span
    dsimp only at hmat_eq
    simp only [Matrix.transpose_apply, boolMat, Matrix.of_apply] at hmat_eq
    cases h1 : f x₁ y <;> cases h2 : f x₂ y <;> simp [h1, h2] at hmat_eq ⊢
  calc (Finset.univ.image (fun x : X => f x)).card
      ≤ Fintype.card (J → Bool) := by
        have := Finset.card_le_card_of_injOn restrictJ
          (fun _ _ => Finset.mem_univ _) hinj
        simpa using this
    _ = 2 ^ J.card := by simp
    _ ≤ 2 ^ (boolMat f).rank := Nat.pow_le_pow_right (by norm_num) hJ_card

/-- Concrete deduplication onto subtypes of `X` and `Y` (avoiding universe issues):
there exist `A₀ : Finset X` and `B₀ : Finset Y` and retractions `φ : X → A₀`, `ψ : Y → B₀`
such that `f x y = f (φ x).1 (ψ y).1`, `A₀.card ≤ 2^r`, `B₀.card ≤ 2^r`, and
`(boolMat (fun (a : A₀) (b : B₀) => f a.1 b.1)).rank ≤ (boolMat f).rank`. -/
lemma exists_dedup_subtypes {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ (A₀ : Finset X) (B₀ : Finset Y) (φ : X → A₀) (ψ : Y → B₀),
      A₀.card ≤ 2 ^ (boolMat f).rank ∧
      B₀.card ≤ 2 ^ (boolMat f).rank ∧
      (∀ x y, f x y = f (φ x).1 (ψ y).1) ∧
      (boolMat (fun (a : A₀) (b : B₀) => f a.1 b.1)).rank ≤ (boolMat f).rank := by
  classical
  -- Step 1: Pick one representative x ∈ X for each distinct row in image (fun x => f x).
  let rows : Finset (Y → Bool) := Finset.univ.image (fun x : X => f x)
  have hrepX : ∀ r ∈ rows, ∃ x : X, f x = r := fun r hr => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hr
    exact ⟨x, hx⟩
  choose repX hrepX_eq using hrepX
  let A₀ : Finset X := rows.attach.image fun r => repX r.1 r.2
  have hA₀_card : A₀.card ≤ 2 ^ (boolMat f).rank := by
    calc A₀.card ≤ rows.attach.card := Finset.card_image_le
      _ = rows.card := Finset.card_attach
      _ ≤ 2 ^ (boolMat f).rank := card_distinct_rows_le f
  let φ : X → A₀ := fun x =>
    ⟨repX (f x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
     Finset.mem_image.mpr ⟨⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩,
       Finset.mem_attach _ _, rfl⟩⟩
  have hφ_eq : ∀ x y, f (φ x).1 y = f x y := fun x y => by
    have := congr_fun (hrepX_eq (f x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))) y
    exact this
  -- Step 2: Pick one representative y ∈ Y for each distinct column.
  let fT : Y → X → Bool := fun y x => f x y
  let cols : Finset (X → Bool) := Finset.univ.image (fun y : Y => fT y)
  have hrepY : ∀ c ∈ cols, ∃ y : Y, fT y = c := fun c hc => by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hc
    exact ⟨y, hy⟩
  choose repY hrepY_eq using hrepY
  let B₀ : Finset Y := cols.attach.image fun c => repY c.1 c.2
  have hB₀_card : B₀.card ≤ 2 ^ (boolMat f).rank := by
    have hrankT : (boolMat fT).rank = (boolMat f).rank := by
      have : boolMat fT = (boolMat f)ᵀ := by ext y x; rfl
      rw [this, Matrix.rank_transpose]
    calc B₀.card ≤ cols.attach.card := Finset.card_image_le
      _ = cols.card := Finset.card_attach
      _ ≤ 2 ^ (boolMat fT).rank := card_distinct_rows_le fT
      _ = 2 ^ (boolMat f).rank := by rw [hrankT]
  let ψ : Y → B₀ := fun y =>
    ⟨repY (fT y) (Finset.mem_image_of_mem _ (Finset.mem_univ y)),
     Finset.mem_image.mpr ⟨⟨fT y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩,
       Finset.mem_attach _ _, rfl⟩⟩
  have hψ_eq : ∀ x y, f x (ψ y).1 = f x y := fun x y => by
    have := congr_fun (hrepY_eq (fT y) (Finset.mem_image_of_mem _ (Finset.mem_univ y))) x
    exact this
  refine ⟨A₀, B₀, φ, ψ, hA₀_card, hB₀_card, ?_, ?_⟩
  · intro x y
    rw [hψ_eq, hφ_eq]
  · have hsub : boolMat (fun (a : A₀) (b : B₀) => f a.1 b.1) =
        (boolMat f).submatrix (fun a : A₀ => a.1) (fun b : B₀ => b.1) := by
      ext a b; rfl
    rw [hsub]
    exact MonochromaticRect.rank_submatrix_le (boolMat f) A₀ B₀

/-- **Monochromatic Subrectangle Rank-Nullity Lemma**:
If `f` is constant on `A × B`, then
`rank(boolMat f|_{A × Y}) + rank(boolMat f|_{X × B}) ≤ rank(boolMat f) + 1`. -/
lemma rank_add_rank_le_of_monochromatic {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (b : Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, f x y = b) :
    (boolMat (fun (a : A) (y : Y) => f a.1 y)).rank +
    (boolMat (fun (x : X) (y : B) => f x y.1)).rank ≤
    (boolMat f).rank + 1 := by
  classical
  let M : Matrix X Y ℝ := boolMat f
  let M₁ : Matrix A Y ℝ := boolMat (fun (a : A) (y : Y) => f a.1 y)
  let M₂ : Matrix X B ℝ := boolMat (fun (x : X) (y : B) => f x y.1)
  -- Row spaces in (Y → ℝ).
  let W : Submodule ℝ (Y → ℝ) := LinearMap.range Mᵀ.mulVecLin
  let U : Submodule ℝ (Y → ℝ) := LinearMap.range M₁ᵀ.mulVecLin
  have hW_dim : Module.finrank ℝ W = M.rank := Matrix.rank_transpose M
  have hU_dim : Module.finrank ℝ U = M₁.rank := Matrix.rank_transpose M₁
  -- U ≤ W because every row of M₁ is a row of M.
  have hUW : U ≤ W := by
    rintro v ⟨w, rfl⟩
    refine ⟨fun x => if hx : x ∈ A then w ⟨x, hx⟩ else 0, ?_⟩
    ext y
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      M, M₁, boolMat, Matrix.of_apply]
    calc ∑ x : X, (if f x y = true then (1 : ℝ) else 0) * (if hx : x ∈ A then w ⟨x, hx⟩ else 0)
        = ∑ x ∈ A, (if f x y = true then (1 : ℝ) else 0) * (if hx : x ∈ A then w ⟨x, hx⟩ else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_).symm
            simp [hx]
      _ = ∑ a : A, (if f a.1 y = true then (1 : ℝ) else 0) * w a := by
            rw [← Finset.sum_coe_sort A
              (fun x => (if f x y = true then (1 : ℝ) else 0) * if hx : x ∈ A then w ⟨x, hx⟩ else 0)]
            refine Finset.sum_congr rfl fun a _ => by simp [a.2]
  -- Projection π : (Y → ℝ) →ₗ[ℝ] (B → ℝ) restricting to columns in B.
  let π : (Y → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun v y => v y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- π(W) = range M₂ᵀ.mulVecLin, so finrank (π(W)) = M₂.rank.
  have hπW_eq : Submodule.map π W = LinearMap.range M₂ᵀ.mulVecLin := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, W]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨w, ?_⟩
      ext y
      rfl
    · rintro ⟨w, rfl⟩
      refine ⟨Mᵀ.mulVecLin w, ⟨w, rfl⟩, ?_⟩
      ext y
      rfl
  have hπW_dim : Module.finrank ℝ (Submodule.map π W) = M₂.rank := by
    rw [hπW_eq]
    exact Matrix.rank_transpose M₂
  -- π(U) ≤ span {const 1}, so finrank (π(U)) ≤ 1.
  have hπU_dim : Module.finrank ℝ (Submodule.map π U) ≤ 1 := by
    have hle : Submodule.map π U ≤ Submodule.span ℝ {fun _ : B => (1 : ℝ)} := by
      rintro v ⟨_, ⟨w, rfl⟩, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(if b then (1 : ℝ) else 0) * ∑ a : A, w a, ?_⟩
      ext y
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, M₁, boolMat, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, mul_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hmono a.1 a.2 y.1 y.2]
    calc Module.finrank ℝ (Submodule.map π U)
        ≤ Module.finrank ℝ (Submodule.span ℝ {fun _ : B => (1 : ℝ)}) := Submodule.finrank_mono hle
      _ ≤ 1 := (finrank_span_le_card _).trans (by simp)
  -- Rank-nullity on π|_W and π|_U.
  let πW : W →ₗ[ℝ] (B → ℝ) := π.comp W.subtype
  let πU : U →ₗ[ℝ] (B → ℝ) := π.comp U.subtype
  have hrangeW : LinearMap.range πW = Submodule.map π W := by
    ext v; simp [πW, Submodule.mem_map]
  have hrangeU : LinearMap.range πU = Submodule.map π U := by
    ext v; simp [πU, Submodule.mem_map]
  have hrnW := LinearMap.finrank_range_add_finrank_ker πW
  have hrnU := LinearMap.finrank_range_add_finrank_ker πU
  rw [hrangeW, hW_dim, hπW_dim] at hrnW
  rw [hrangeU, hU_dim] at hrnU
  -- ker(πU) injects into ker(πW) via the inclusion U ≤ W.
  have hker_le : Module.finrank ℝ (LinearMap.ker πU) ≤ Module.finrank ℝ (LinearMap.ker πW) := by
    let incl : LinearMap.ker πU →ₗ[ℝ] LinearMap.ker πW :=
      { toFun := fun u => ⟨⟨u.1.1, hUW u.1.2⟩, u.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun u₁ u₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker πW => z.1.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  change M₁.rank + M₂.rank ≤ M.rank + 1
  omega

/-- Restricting rows of a matrix to a `Finset` does not increase its rank. -/
lemma rank_restrict_rows_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (A : Finset X) :
    (Matrix.of fun (a : A) (y : Y) => M a.1 y).rank ≤ M.rank := by
  let projA : (X → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun v a => v a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfac : (Matrix.of fun (a : A) (y : Y) => M a.1 y).mulVecLin = projA.comp M.mulVecLin := by
    refine LinearMap.ext fun w => funext fun a => rfl
  change Module.finrank ℝ (LinearMap.range (Matrix.of fun (a : A) (y : Y) => M a.1 y).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range M.mulVecLin)
  rw [hfac, LinearMap.range_comp]
  exact Submodule.finrank_map_le projA _

/-- Restricting columns of a matrix to a `Finset` does not increase its rank. -/
lemma rank_restrict_cols_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (B : Finset Y) :
    (Matrix.of fun (x : X) (b : B) => M x b.1).rank ≤ M.rank := by
  rw [← Matrix.rank_transpose, ← Matrix.rank_transpose M]
  exact rank_restrict_rows_le Mᵀ B

/-! ### Part 3: Base Cases (`rank ≤ 1`) and Nisan–Wigderson Leaf-Count Protocol -/

/-- If `rank(boolMat f) = 0`, then `f` is identically `false`, so there is a 1-leaf `CommTree`. -/
lemma exists_commTree_rank_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr : (boolMat f).rank = 0) :
    ∃ P : CommTree X Y, P.eval = f ∧ P.leaves ≤ 3 := by
  classical
  refine ⟨.leaf false, ?_, by simp [CommTree.leaves]⟩
  funext x y
  simp only [CommTree.eval]
  have hbot : LinearMap.range (boolMat f).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hv : (boolMat f).mulVec (Pi.single y 1) = 0 := by
    have hmem : (boolMat f).mulVec (Pi.single y 1) ∈ LinearMap.range (boolMat f).mulVecLin :=
      ⟨Pi.single y 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hval := congr_fun hv x
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, boolMat, Matrix.of_apply] at hval
  cases hfx : f x y <;> simp [hfx] at hval ⊢

/-- If `rank(boolMat f) = 1`, then `f` has a `CommTree` with at most `3` leaves. -/
lemma exists_commTree_rank_one {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr : (boolMat f).rank = 1) :
    ∃ P : CommTree X Y, P.eval = f ∧ P.leaves ≤ 3 := by
  classical
  -- First, there exists (x₀, y₀) with f x₀ y₀ = true (otherwise boolMat f = 0, rank 0).
  have hex : ∃ x₀ : X, ∃ y₀ : Y, f x₀ y₀ = true := by
    by_contra hall
    push Not at hall
    have h0 : boolMat f = 0 := by
      ext x y
      have hfx : f x y = false := Bool.eq_false_iff.mpr (hall x y)
      simp [boolMat, hfx]
    rw [h0] at hr
    have hr0 : (0 : Matrix X Y ℝ).rank = 0 := by
      change Module.finrank ℝ (LinearMap.range (0 : Matrix X Y ℝ).mulVecLin) = 0
      have : LinearMap.range (0 : Matrix X Y ℝ).mulVecLin = ⊥ := by
        ext v; simp
      rw [this]; exact finrank_bot ℝ _
    omega
  obtain ⟨x₀, y₀, hf0⟩ := hex
  -- The row space W = range (boolMat f)ᵀ.mulVecLin has dimension 1 and contains row x₀ ≠ 0.
  let row : X → (Y → ℝ) := fun x y => boolMat f x y
  let W : Submodule ℝ (Y → ℝ) := LinearMap.range (boolMat f)ᵀ.mulVecLin
  have hW_dim : Module.finrank ℝ W = 1 := by
    have := Matrix.rank_transpose (boolMat f)
    exact this.trans hr
  have hrow_mem : ∀ x : X, row x ∈ W := fun x => by
    refine ⟨Pi.single x 1, ?_⟩
    ext y
    simp [row]
  have hrow0_ne : row x₀ ≠ 0 := by
    intro h
    have := congr_fun h y₀
    simp [row, boolMat, hf0] at this
  -- Therefore W = span {row x₀}.
  have hW_eq : Submodule.span ℝ ({⟨row x₀, hrow_mem x₀⟩} : Set W) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hne : (⟨row x₀, hrow_mem x₀⟩ : W) ≠ 0 := fun h => hrow0_ne (congrArg Subtype.val h)
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({⟨row x₀, hrow_mem x₀⟩} : Set W)) = 1 :=
      finrank_span_singleton hne
    rw [h1, hW_dim]
  -- So every row x is a scalar multiple of row x₀, and evaluating at y₀ gives the scalar = boolMat f x y₀.
  have hfact : ∀ x y, f x y = (f x y₀ && f x₀ y) := by
    intro x y
    have hmem : (⟨row x, hrow_mem x⟩ : W) ∈ Submodule.span ℝ ({⟨row x₀, hrow_mem x₀⟩} : Set W) := by
      rw [hW_eq]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hceq : ∀ y' : Y, c * row x₀ y' = row x y' := fun y' => by
      have := congr_fun (congrArg Subtype.val hc) y'
      simpa using this
    have hc_val : c = row x y₀ := by
      have := hceq y₀
      simp [row, boolMat, hf0] at this
      exact this
    have hy_eq := hceq y
    rw [hc_val] at hy_eq
    simp only [row, boolMat, Matrix.of_apply] at hy_eq
    cases h1 : f x y <;> cases h2 : f x y₀ <;> cases h3 : f x₀ y <;> simp [h1, h2, h3] at hy_eq ⊢
  refine ⟨.sendLeft (fun x => f x y₀) fun
    | false => .leaf false
    | true => .sendRight (fun y => f x₀ y) fun b => .leaf b, ?_, by simp [CommTree.leaves]⟩
  funext x y
  rw [hfact x y]
  cases h1 : f x y₀ <;> simp [CommTree.eval, h1]

/-- Helper bound function `B(r)` for the Nisan–Wigderson leaf-count induction:
`B(r) = 3` for `r ≤ 1`, and `B(r) = 3 * 2 ^ (300 * √r * log₂ r)` for `r ≥ 2`. -/
noncomputable def leafBound (r : ℕ) : ℝ :=
  if r ≤ 1 then 3 else 3 * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))

lemma leafBound_pos (r : ℕ) : 0 < leafBound r := by
  unfold leafBound
  split_ifs <;> positivity

lemma leafBound_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : leafBound r₁ ≤ leafBound r₂ := by
  unfold leafBound
  split_ifs with h1 h2 h2
  · exact le_refl _
  · have hr2 : (2 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (show 2 ≤ r₂ by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_nn : 0 ≤ Real.logb 2 (r₂ : ℝ) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (300 * Real.sqrt (r₂ : ℝ) * Real.logb 2 (r₂ : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  · omega
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
    have hr1 : (2 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (show 2 ≤ r₁ by omega)
    have hr12 : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast h
    have hsqrt : Real.sqrt (r₁ : ℝ) ≤ Real.sqrt (r₂ : ℝ) := Real.sqrt_le_sqrt hr12
    have hlog : Real.logb 2 (r₁ : ℝ) ≤ Real.logb 2 (r₂ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hr12
    have hlog_nn : 0 ≤ Real.logb 2 (r₁ : ℝ) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num)))
    have hmul : Real.sqrt (r₁ : ℝ) * Real.logb 2 (r₁ : ℝ) ≤
        Real.sqrt (r₂ : ℝ) * Real.logb 2 (r₂ : ℝ) :=
      mul_le_mul hsqrt hlog hlog_nn (Real.sqrt_nonneg _)
    linarith

/-- Key algebraic step in the Nisan–Wigderson induction:
for `r ≥ 2` and `r₁ ≤ (r + 1) / 2`,
`(2 * r) * leafBound r₁ ≤ 2 ^ (-(47 * √r * log₂ r)) * leafBound r`. -/
lemma leafBound_step {r r₁ : ℕ} (hr : 2 ≤ r) (hr₁ : r₁ ≤ (r + 1) / 2) :
    (2 * (r : ℝ)) * leafBound r₁ ≤
      (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) * leafBound r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge1 : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hrR
  have hsqrtr_ge1 : 1 ≤ Real.sqrt (r : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsr_ge1 : 1 ≤ Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by nlinarith
  have h2r_le : 2 * (r : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
    have h1 : 2 * (r : ℝ) = (2 : ℝ) ^ (1 + Real.logb 2 (r : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    rw [h1]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have hr_gt1 : ¬ (r ≤ 1) := by omega
  simp only [leafBound, hr_gt1, ↓reduceIte]
  by_cases h1 : r₁ ≤ 1
  · simp only [h1, ↓reduceIte]
    calc 2 * (r : ℝ) * 3
        ≤ (2 : ℝ) ^ (2 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) * 3 := by
          nlinarith
      _ = 3 * (2 : ℝ) ^ (2 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
      _ ≤ 3 * (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) +
            300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
          linarith
      _ = (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) *
            (3 * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) := by
          rw [Real.rpow_add (by norm_num)]; ring
  · simp only [h1, ↓reduceIte]
    -- Since r₁ ≥ 2 and r₁ ≤ (r + 1) / 2, we have 3 * r₁ ≤ 2 * r.
    have hr1_le : (r₁ : ℝ) ≤ (2 / 3 : ℝ) * (r : ℝ) := by
      have h3 : 3 * r₁ ≤ 2 * r := by omega
      have h3R : (3 : ℝ) * (r₁ : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h3
      linarith
    have hsqrt_r1 : Real.sqrt (r₁ : ℝ) ≤ (5 / 6 : ℝ) * Real.sqrt (r : ℝ) := by
      have h2536 : (r₁ : ℝ) ≤ (5 / 6 : ℝ) ^ 2 * (r : ℝ) := by linarith
      calc Real.sqrt (r₁ : ℝ) ≤ Real.sqrt ((5 / 6 : ℝ) ^ 2 * (r : ℝ)) := Real.sqrt_le_sqrt h2536
        _ = Real.sqrt ((5 / 6 : ℝ) ^ 2) * Real.sqrt (r : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = (5 / 6 : ℝ) * Real.sqrt (r : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
    have hlog_r1 : Real.logb 2 (r₁ : ℝ) ≤ Real.logb 2 (r : ℝ) := by
      have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := by
        have : 2 ≤ r₁ := by omega
        positivity
      exact Real.logb_le_logb_of_le (by norm_num) hr1_pos (by linarith)
    have hlog_r1_nn : 0 ≤ Real.logb 2 (r₁ : ℝ) := by
      have : (2 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (show 2 ≤ r₁ by omega)
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
    have hprod_r1 : Real.sqrt (r₁ : ℝ) * Real.logb 2 (r₁ : ℝ) ≤
        (5 / 6 : ℝ) * (Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
      have := mul_le_mul hsqrt_r1 hlog_r1 hlog_r1_nn (by positivity)
      linarith
    calc (2 * (r : ℝ)) * (3 * (2 : ℝ) ^ (300 * Real.sqrt (r₁ : ℝ) * Real.logb 2 (r₁ : ℝ)))
        ≤ (2 : ℝ) ^ (2 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) *
            (3 * (2 : ℝ) ^ (300 * Real.sqrt (r₁ : ℝ) * Real.logb 2 (r₁ : ℝ))) := by
          refine mul_le_mul_of_nonneg_right h2r_le (by positivity)
      _ = 3 * (2 : ℝ) ^ (2 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) +
            300 * Real.sqrt (r₁ : ℝ) * Real.logb 2 (r₁ : ℝ)) := by
          rw [Real.rpow_add (by norm_num)]; ring
      _ ≤ 3 * (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) +
            300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
          linarith
      _ = (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) *
            (3 * (2 : ℝ) ^ (300 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) := by
          rw [Real.rpow_add (by norm_num)]; ring

/-- **Nisan–Wigderson (1995) / Lovett (2016) Leaf-Count Protocol Theorem**:
For any finite types `X, Y` (in `Type`) and `f : X → Y → Bool`, setting `r = (boolMat f).rank`,
there exists a `CommTree X Y` computing `f` with at most
`(1 + Real.log (Fintype.card X * Fintype.card Y)) * leafBound r` leaves (when `X, Y` are nonempty
and `|X| * |Y| ≤ 2 ^ (2 * r)`), and hence unconditionally at most
`(1 + 2 * r) * leafBound r` leaves. -/
theorem exists_commTree_leaves_bound :
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (boolMat f).rank ≤ r →
      ∃ P : CommTree X Y, P.eval = f ∧
        (P.leaves : ℝ) ≤ (1 + 2 * (r : ℝ)) * leafBound r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih_r =>
    -- First prove the sharper N-dependent bound for matrices with |X| * |Y| ≤ 2 ^ (2 * r).
    have hinner : ∀ (N : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (boolMat f).rank ≤ r →
        Fintype.card X * Fintype.card Y ≤ N →
        Fintype.card X * Fintype.card Y ≤ 2 ^ (2 * r) →
        ∃ P : CommTree X Y, P.eval = f ∧
          (P.leaves : ℝ) ≤
            (1 + Real.log (max 1 (Fintype.card X * Fintype.card Y : ℝ))) * leafBound r := by
      intro N
      induction N using Nat.strongRecOn with
      | ind N ih_N =>
        intro X Y _ _ f hr hN hN_cap
        classical
        -- Handle empty X or Y.
        by_cases hXY : Fintype.card X * Fintype.card Y = 0
        · refine ⟨.leaf false, ?_, ?_⟩
          · funext x y
            have hx : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
            have hy : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
            have : 0 < Fintype.card X * Fintype.card Y := Nat.mul_pos hx hy
            omega
          · simp only [CommTree.leaves, Nat.cast_one]
            have hlog_nn : 0 ≤ Real.log (max 1 (Fintype.card X * Fintype.card Y : ℝ)) :=
              Real.log_nonneg (le_max_left _ _)
            have hB3 : (3 : ℝ) ≤ leafBound r := by
              have := leafBound_mono (Nat.zero_le r)
              simpa [leafBound] using this
            nlinarith
        have hX_ne : Nonempty X :=
          Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hXY))
        have hY_ne : Nonempty Y :=
          Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hXY))
        have hXY_pos : 1 ≤ Fintype.card X * Fintype.card Y := by omega
        have hmax_eq : max (1 : ℝ) (Fintype.card X * Fintype.card Y : ℝ) =
            (Fintype.card X * Fintype.card Y : ℝ) :=
          max_eq_right (by exact_mod_cast hXY_pos)
        rw [hmax_eq]
        -- Handle (boolMat f).rank < r via ih_r? Wait: we only need rank ≤ 1 vs rank ≥ 2,
        -- and if (boolMat f).rank < r we can also just use ih_r directly!
        by_cases hr0 : (boolMat f).rank = 0
        · obtain ⟨P, hPeval, hPleaves⟩ := exists_commTree_rank_zero f hr0
          refine ⟨P, hPeval, ?_⟩
          have hlog_nn : 0 ≤ Real.log (Fintype.card X * Fintype.card Y : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hXY_pos)
          have hB3 : (3 : ℝ) ≤ leafBound r := by
            have := leafBound_mono (Nat.zero_le r)
            simpa [leafBound] using this
          have hPl : (P.leaves : ℝ) ≤ 3 := by exact_mod_cast hPleaves
          nlinarith
        by_cases hr1 : (boolMat f).rank = 1
        · obtain ⟨P, hPeval, hPleaves⟩ := exists_commTree_rank_one f hr1
          refine ⟨P, hPeval, ?_⟩
          have hlog_nn : 0 ≤ Real.log (Fintype.card X * Fintype.card Y : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hXY_pos)
          have hB3 : (3 : ℝ) ≤ leafBound r := by
            have := leafBound_mono (Nat.zero_le r)
            simpa [leafBound] using this
          have hPl : (P.leaves : ℝ) ≤ 3 := by exact_mod_cast hPleaves
          nlinarith
        -- Now 2 ≤ (boolMat f).rank ≤ r.
        set r' := (boolMat f).rank
        have hr'2 : 2 ≤ r' := by omega
        have hr2 : 2 ≤ r := by omega
        -- Obtain a large monochromatic rectangle A × B for f.
        obtain ⟨A, B, b, hmono, hAB_r'⟩ :=
          MonochromaticRect.exists_monochromatic_rect f hX_ne hY_ne hr'2
        -- Monotonicity of δ(r) = 2^(-(47 * √r * log₂ r)): since 2 ≤ r' ≤ r, δ(r) ≤ δ(r').
        let δ : ℝ := (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)))
        have hδ_pos : 0 < δ := by positivity
        have hδ_le_one : δ ≤ 1 := by
          have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogb_nn : 0 ≤ Real.logb 2 (r : ℝ) := by
            rw [Real.logb]; exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [Real.sqrt_nonneg (r : ℝ)])
        have hδ_mono : δ ≤ (2 : ℝ) ^ (-(47 * Real.sqrt (r' : ℝ) * Real.logb 2 (r' : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hr'R : (2 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'2
          have hr'r : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hsqrt : Real.sqrt (r' : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt hr'r
          have hlog : Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (r : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hr'r
          have hlog_nn : 0 ≤ Real.logb 2 (r' : ℝ) := by
            rw [Real.logb]
            exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num)))
          have hmul : Real.sqrt (r' : ℝ) * Real.logb 2 (r' : ℝ) ≤
              Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) :=
            mul_le_mul hsqrt hlog hlog_nn (Real.sqrt_nonneg _)
          linarith
        have hAB : δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
            (A.card : ℝ) * (B.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hδ_mono (by positivity)) hAB_r'
        have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hAB
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by
          by_contra h0; push Not at h0
          have h0' : A.card = 0 := by omega
          simp [h0'] at hAB_pos)
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by
          by_contra h0; push Not at h0
          have h0' : B.card = 0 := by omega
          simp [h0'] at hAB_pos)
        have hA_ge : δ * (Fintype.card X : ℝ) ≤ (A.card : ℝ) := by
          have hB_le : (B.card : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Finset.card_le_univ B
          have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
            have := Fintype.card_pos_iff.mpr hY_ne; positivity
          have h1 : δ * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
              (A.card : ℝ) * (Fintype.card Y : ℝ) := by
            calc δ * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
                = δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
              _ ≤ (A.card : ℝ) * (B.card : ℝ) := hAB
              _ ≤ (A.card : ℝ) * (Fintype.card Y : ℝ) :=
                  mul_le_mul_of_nonneg_left hB_le (by positivity)
          exact le_of_mul_le_mul_right h1 hY_pos
        have hB_ge : δ * (Fintype.card Y : ℝ) ≤ (B.card : ℝ) := by
          have hA_le : (A.card : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Finset.card_le_univ A
          have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by
            have := Fintype.card_pos_iff.mpr hX_ne; positivity
          have h1 : δ * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ) ≤
              (B.card : ℝ) * (Fintype.card X : ℝ) := by
            calc δ * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ)
                = δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
              _ ≤ (A.card : ℝ) * (B.card : ℝ) := hAB
              _ ≤ (Fintype.card X : ℝ) * (B.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hA_le (by positivity)
              _ = (B.card : ℝ) * (Fintype.card X : ℝ) := by ring
          exact le_of_mul_le_mul_right h1 hX_pos
        -- Apply monochromatic subrectangle rank-nullity.
        have hrn := rank_add_rank_le_of_monochromatic f A B b hmono
        set r₁ := (r + 1) / 2
        have hr₁_lt : r₁ < r := by omega
        have h12r1 : (1 + 2 * (r₁ : ℝ)) ≤ 2 * (r : ℝ) := by
          have : 1 + 2 * r₁ ≤ 2 * r := by omega
          exact_mod_cast this
        have hstep_B : (1 + 2 * (r₁ : ℝ)) * leafBound r₁ ≤ δ * leafBound r := by
          calc (1 + 2 * (r₁ : ℝ)) * leafBound r₁
              ≤ (2 * (r : ℝ)) * leafBound r₁ :=
                mul_le_mul_of_nonneg_right h12r1 (le_of_lt (leafBound_pos r₁))
            _ ≤ δ * leafBound r := leafBound_step hr2 (le_refl r₁)
        have hcases : (boolMat (fun (a : A) (y : Y) => f a.1 y)).rank ≤ r₁ ∨
            (boolMat (fun (x : X) (y : B) => f x y.1)).rank ≤ r₁ := by omega
        rcases hcases with hleft | hright
        · -- Case 1: rank(f|_{A × Y}) ≤ r₁. Alice splits on x ∈ A.
          obtain ⟨P₁, hP₁eval, hP₁leaves⟩ := ih_r r₁ hr₁_lt A Y (fun a y => f a.1 y) hleft
          let Ac : Finset X := Finset.univ \ A
          by_cases hAc : Ac.card = 0
          · -- Every x ∈ X is in A.
            have hmemA : ∀ x : X, x ∈ A := fun x => by
              by_contra hx
              have hxAc : x ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
              exact Finset.notMem_empty x (Finset.card_eq_zero.mp hAc ▸ hxAc)
            refine ⟨P₁.comap (fun x => ⟨x, hmemA x⟩) id, ?_, ?_⟩
            · funext x y
              rw [CommTree.eval_comap, hP₁eval]; rfl
            · rw [CommTree.leaves_comap]
              have hlog_nn : 0 ≤ Real.log (Fintype.card X * Fintype.card Y : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hXY_pos)
              calc (P₁.leaves : ℝ) ≤ (1 + 2 * (r₁ : ℝ)) * leafBound r₁ := hP₁leaves
                _ ≤ δ * leafBound r := hstep_B
                _ ≤ 1 * leafBound r := mul_le_mul_of_nonneg_right hδ_le_one (le_of_lt (leafBound_pos r))
                _ ≤ (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ)) * leafBound r := by
                    nlinarith [leafBound_pos r]
          · -- Ac is nonempty.
            have hAc_ne : Ac.Nonempty := Finset.card_pos.mp (by omega)
            have hAc_card : Ac.card + A.card = Fintype.card X := by
              have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset X) A
              simpa [Ac] using h1
            have hN₂_lt : Fintype.card Ac * Fintype.card Y < N := by
              simp only [Fintype.card_coe]
              have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
              have hY_pos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hY_ne
              have hlt : Ac.card < Fintype.card X := by omega
              have hmul_lt : Ac.card * Fintype.card Y < Fintype.card X * Fintype.card Y :=
                Nat.mul_lt_mul_of_pos_right hlt hY_pos
              omega
            have hN₂_cap : Fintype.card Ac * Fintype.card Y ≤ 2 ^ (2 * r) := by
              simp only [Fintype.card_coe]
              have hle : Ac.card ≤ Fintype.card X := by omega
              exact le_trans (Nat.mul_le_mul_right _ hle) hN_cap
            have hrank_Ac : (boolMat (fun (a : Ac) (y : Y) => f a.1 y)).rank ≤ r :=
              le_trans (rank_restrict_rows_le (boolMat f) Ac) hr
            obtain ⟨P₂, hP₂eval, hP₂leaves⟩ :=
              ih_N (Fintype.card Ac * Fintype.card Y) hN₂_lt Ac Y (fun a y => f a.1 y)
                hrank_Ac (le_refl _) hN₂_cap
            have ⟨a₀, ha₀⟩ := hA_ne
            have ⟨ac₀, hac₀⟩ := hAc_ne
            let φ₁ : X → A := fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨a₀, ha₀⟩
            let φ₂ : X → Ac := fun x => if hx : x ∈ Ac then ⟨x, hx⟩ else ⟨ac₀, hac₀⟩
            let P : CommTree X Y :=
              .sendLeft (fun x => decide (x ∈ A)) fun
                | true => P₁.comap φ₁ id
                | false => P₂.comap φ₂ id
            refine ⟨P, ?_, ?_⟩
            · funext x y
              simp only [P, CommTree.eval]
              by_cases hx : x ∈ A
              · simp only [hx, decide_true, CommTree.eval_comap, hP₁eval, φ₁, id_eq, dite_true]
              · have hxAc : x ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
                simp only [hx, decide_false, CommTree.eval_comap, hP₂eval, φ₂, id_eq, hxAc, dite_true]
            · have hP_leaves : (P.leaves : ℝ) = (P₁.leaves : ℝ) + (P₂.leaves : ℝ) := by
                simp only [P, CommTree.leaves, CommTree.leaves_comap, Nat.cast_add, add_comm]
              rw [hP_leaves]
              have hN₂_pos : 1 ≤ Fintype.card Ac * Fintype.card Y := by
                simp only [Fintype.card_coe]
                exact Nat.mul_pos (Finset.card_pos.mpr hAc_ne) (Fintype.card_pos_iff.mpr hY_ne)
              have hmax₂ : max (1 : ℝ) (Fintype.card Ac * Fintype.card Y : ℝ) =
                  (Fintype.card Ac * Fintype.card Y : ℝ) := max_eq_right (by exact_mod_cast hN₂_pos)
              rw [hmax₂] at hP₂leaves
              -- Bound log(N₂) ≤ log(N) - δ.
              have hN₂_le : (Fintype.card Ac * Fintype.card Y : ℝ) ≤
                  (1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
                simp only [Fintype.card_coe]
                have hAc_le : (Ac.card : ℝ) ≤ (1 - δ) * (Fintype.card X : ℝ) := by
                  have hsumR : (Ac.card : ℝ) + (A.card : ℝ) = (Fintype.card X : ℝ) := by
                    exact_mod_cast hAc_card
                  linarith
                calc (Ac.card : ℝ) * (Fintype.card Y : ℝ)
                    ≤ ((1 - δ) * (Fintype.card X : ℝ)) * (Fintype.card Y : ℝ) :=
                      mul_le_mul_of_nonneg_right hAc_le (by positivity)
                  _ = (1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
              have h1mδ_pos : 0 < 1 - δ := by
                have hAc_pos : (0 : ℝ) < (Ac.card : ℝ) := by
                  have := Finset.card_pos.mpr hAc_ne; positivity
                have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by
                  have := Fintype.card_pos_iff.mpr hX_ne; positivity
                have hsumR : (Ac.card : ℝ) + (A.card : ℝ) = (Fintype.card X : ℝ) := by
                  exact_mod_cast hAc_card
                nlinarith
              have hlog_drop : Real.log (Fintype.card Ac * Fintype.card Y : ℝ) ≤
                  Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ := by
                have hN₂_posR : (0 : ℝ) < (Fintype.card Ac * Fintype.card Y : ℝ) := by
                  exact_mod_cast hN₂_pos
                have hN_posR : (0 : ℝ) < (Fintype.card X * Fintype.card Y : ℝ) := by
                  exact_mod_cast hXY_pos
                calc Real.log (Fintype.card Ac * Fintype.card Y : ℝ)
                    ≤ Real.log ((1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
                      Real.log_le_log hN₂_posR hN₂_le
                  _ = Real.log (1 - δ) + Real.log ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
                      Real.log_mul (ne_of_gt h1mδ_pos) (ne_of_gt hN_posR)
                  _ ≤ (-δ) + Real.log ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
                      have := Real.log_le_sub_one_of_pos h1mδ_pos
                      linarith
                  _ = Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ := by ring
              have hP₂_bound : (P₂.leaves : ℝ) ≤
                  (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ) * leafBound r := by
                calc (P₂.leaves : ℝ)
                    ≤ (1 + Real.log (Fintype.card Ac * Fintype.card Y : ℝ)) * leafBound r := hP₂leaves
                  _ ≤ (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ) * leafBound r :=
                      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (leafBound_pos r))
              linarith [hP₁leaves, hstep_B, hP₂_bound]
        · -- Case 2: rank(f|_{X × B}) ≤ r₁. Bob splits on y ∈ B (symmetric).
          obtain ⟨P₁, hP₁eval, hP₁leaves⟩ := ih_r r₁ hr₁_lt X B (fun x y => f x y.1) hright
          let Bc : Finset Y := Finset.univ \ B
          by_cases hBc : Bc.card = 0
          · have hmemB : ∀ y : Y, y ∈ B := fun y => by
              by_contra hy
              have hyBc : y ∈ Bc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
              exact Finset.notMem_empty y (Finset.card_eq_zero.mp hBc ▸ hyBc)
            refine ⟨P₁.comap id (fun y => ⟨y, hmemB y⟩), ?_, ?_⟩
            · funext x y
              rw [CommTree.eval_comap, hP₁eval]; rfl
            · rw [CommTree.leaves_comap]
              have hlog_nn : 0 ≤ Real.log (Fintype.card X * Fintype.card Y : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hXY_pos)
              calc (P₁.leaves : ℝ) ≤ (1 + 2 * (r₁ : ℝ)) * leafBound r₁ := hP₁leaves
                _ ≤ δ * leafBound r := hstep_B
                _ ≤ 1 * leafBound r := mul_le_mul_of_nonneg_right hδ_le_one (le_of_lt (leafBound_pos r))
                _ ≤ (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ)) * leafBound r := by
                    nlinarith [leafBound_pos r]
          · have hBc_ne : Bc.Nonempty := Finset.card_pos.mp (by omega)
            have hBc_card : Bc.card + B.card = Fintype.card Y := by
              have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset Y) B
              simpa [Bc] using h1
            have hN₂_lt : Fintype.card X * Fintype.card Bc < N := by
              simp only [Fintype.card_coe]
              have hB_pos : 0 < B.card := Finset.card_pos.mpr hB_ne
              have hX_pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hX_ne
              have hlt : Bc.card < Fintype.card Y := by omega
              have hmul_lt : Fintype.card X * Bc.card < Fintype.card X * Fintype.card Y :=
                Nat.mul_lt_mul_of_pos_left hlt hX_pos
              omega
            have hN₂_cap : Fintype.card X * Fintype.card Bc ≤ 2 ^ (2 * r) := by
              simp only [Fintype.card_coe]
              have hle : Bc.card ≤ Fintype.card Y := by omega
              exact le_trans (Nat.mul_le_mul_left _ hle) hN_cap
            have hrank_Bc : (boolMat (fun (x : X) (y : Bc) => f x y.1)).rank ≤ r :=
              le_trans (rank_restrict_cols_le (boolMat f) Bc) hr
            obtain ⟨P₂, hP₂eval, hP₂leaves⟩ :=
              ih_N (Fintype.card X * Fintype.card Bc) hN₂_lt X Bc (fun x y => f x y.1)
                hrank_Bc (le_refl _) hN₂_cap
            have ⟨b₀, hb₀⟩ := hB_ne
            have ⟨bc₀, hbc₀⟩ := hBc_ne
            let ψ₁ : Y → B := fun y => if hy : y ∈ B then ⟨y, hy⟩ else ⟨b₀, hb₀⟩
            let ψ₂ : Y → Bc := fun y => if hy : y ∈ Bc then ⟨y, hy⟩ else ⟨bc₀, hbc₀⟩
            let P : CommTree X Y :=
              .sendRight (fun y => decide (y ∈ B)) fun
                | true => P₁.comap id ψ₁
                | false => P₂.comap id ψ₂
            refine ⟨P, ?_, ?_⟩
            · funext x y
              simp only [P, CommTree.eval]
              by_cases hy : y ∈ B
              · simp only [hy, decide_true, CommTree.eval_comap, hP₁eval, ψ₁, id_eq, dite_true]
              · have hyBc : y ∈ Bc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
                simp only [hy, decide_false, CommTree.eval_comap, hP₂eval, ψ₂, id_eq, hyBc, dite_true]
            · have hP_leaves : (P.leaves : ℝ) = (P₁.leaves : ℝ) + (P₂.leaves : ℝ) := by
                simp only [P, CommTree.leaves, CommTree.leaves_comap, Nat.cast_add, add_comm]
              rw [hP_leaves]
              have hN₂_pos : 1 ≤ Fintype.card X * Fintype.card Bc := by
                simp only [Fintype.card_coe]
                exact Nat.mul_pos (Fintype.card_pos_iff.mpr hX_ne) (Finset.card_pos.mpr hBc_ne)
              have hmax₂ : max (1 : ℝ) (Fintype.card X * Fintype.card Bc : ℝ) =
                  (Fintype.card X * Fintype.card Bc : ℝ) := max_eq_right (by exact_mod_cast hN₂_pos)
              rw [hmax₂] at hP₂leaves
              have hN₂_le : (Fintype.card X * Fintype.card Bc : ℝ) ≤
                  (1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
                simp only [Fintype.card_coe]
                have hBc_le : (Bc.card : ℝ) ≤ (1 - δ) * (Fintype.card Y : ℝ) := by
                  have hsumR : (Bc.card : ℝ) + (B.card : ℝ) = (Fintype.card Y : ℝ) := by
                    exact_mod_cast hBc_card
                  linarith
                calc (Fintype.card X : ℝ) * (Bc.card : ℝ)
                    ≤ (Fintype.card X : ℝ) * ((1 - δ) * (Fintype.card Y : ℝ)) :=
                      mul_le_mul_of_nonneg_left hBc_le (by positivity)
                  _ = (1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
              have h1mδ_pos : 0 < 1 - δ := by
                have hBc_pos : (0 : ℝ) < (Bc.card : ℝ) := by
                  have := Finset.card_pos.mpr hBc_ne; positivity
                have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
                  have := Fintype.card_pos_iff.mpr hY_ne; positivity
                have hsumR : (Bc.card : ℝ) + (B.card : ℝ) = (Fintype.card Y : ℝ) := by
                  exact_mod_cast hBc_card
                nlinarith
              have hlog_drop : Real.log (Fintype.card X * Fintype.card Bc : ℝ) ≤
                  Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ := by
                have hN₂_posR : (0 : ℝ) < (Fintype.card X * Fintype.card Bc : ℝ) := by
                  exact_mod_cast hN₂_pos
                have hN_posR : (0 : ℝ) < (Fintype.card X * Fintype.card Y : ℝ) := by
                  exact_mod_cast hXY_pos
                calc Real.log (Fintype.card X * Fintype.card Bc : ℝ)
                    ≤ Real.log ((1 - δ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
                      Real.log_le_log hN₂_posR hN₂_le
                  _ = Real.log (1 - δ) + Real.log ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
                      Real.log_mul (ne_of_gt h1mδ_pos) (ne_of_gt hN_posR)
                  _ ≤ (-δ) + Real.log ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
                      have := Real.log_le_sub_one_of_pos h1mδ_pos
                      linarith
                  _ = Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ := by ring
              have hP₂_bound : (P₂.leaves : ℝ) ≤
                  (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ) * leafBound r := by
                calc (P₂.leaves : ℝ)
                    ≤ (1 + Real.log (Fintype.card X * Fintype.card Bc : ℝ)) * leafBound r := hP₂leaves
                  _ ≤ (1 + Real.log (Fintype.card X * Fintype.card Y : ℝ) - δ) * leafBound r :=
                      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (leafBound_pos r))
              linarith [hP₁leaves, hstep_B, hP₂_bound]
    -- Derive the unconditional bound via deduplication.
    intro X Y _ _ f hr
    obtain ⟨A₀, B₀, φ, ψ, hA₀, hB₀, hfeq, hrank_le⟩ := exists_dedup_subtypes f
    let f' : A₀ → B₀ → Bool := fun a b => f a.1 b.1
    have hcap : Fintype.card A₀ * Fintype.card B₀ ≤ 2 ^ (2 * r) := by
      simp only [Fintype.card_coe]
      calc A₀.card * B₀.card
          ≤ 2 ^ (boolMat f).rank * 2 ^ (boolMat f).rank := Nat.mul_le_mul hA₀ hB₀
        _ = 2 ^ (2 * (boolMat f).rank) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨P', hP'eval, hP'leaves⟩ :=
      hinner (Fintype.card A₀ * Fintype.card B₀) A₀ B₀ f' (le_trans hrank_le hr) (le_refl _) hcap
    refine ⟨P'.comap φ ψ, ?_, ?_⟩
    · funext x y
      rw [CommTree.eval_comap, hP'eval]
      exact (hfeq x y).symm
    · rw [CommTree.leaves_comap]
      refine le_trans hP'leaves ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (leafBound_pos r))
      have hlog_le : Real.log (max 1 (Fintype.card A₀ * Fintype.card B₀ : ℝ)) ≤ 2 * (r : ℝ) := by
        have h1 : max (1 : ℝ) (Fintype.card A₀ * Fintype.card B₀ : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
          refine max_le (one_le_pow₀ (by norm_num)) ?_
          exact_mod_cast hcap
        calc Real.log (max 1 (Fintype.card A₀ * Fintype.card B₀ : ℝ))
            ≤ Real.log ((2 : ℝ) ^ (2 * r)) := Real.log_le_log (by positivity) h1
          _ = (2 * (r : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * (r : ℝ) := by
              have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              nlinarith
      linarith

end LogRankConjecture.ProtocolBuilder
