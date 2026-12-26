module

public import Mathlib

@[expose] public section

namespace LogRankConjecture.JohnFactorization

open scoped Matrix BigOperators

/-- Squared Euclidean norm on `Fin r → ℝ`. -/
def normSq {r : ℕ} (v : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, (v i) ^ 2

lemma normSq_nonneg {r : ℕ} (v : Fin r → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_dotProduct {r : ℕ} (v : Fin r → ℝ) : normSq v = dotProduct v v := by
  simp [normSq, dotProduct, sq]

lemma normSq_eq_zero {r : ℕ} {v : Fin r → ℝ} : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin r => (v j) ^ 2)
        (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      unfold normSq at h
      linarith [sq_nonneg (v i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [normSq]

lemma normSq_smul {r : ℕ} (c : ℝ) (v : Fin r → ℝ) : normSq (c • v) = c ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma normSq_continuous {r : ℕ} : Continuous (normSq (r := r)) := by
  unfold normSq
  fun_prop

/-- Rank-`r` factorization of `M : Matrix X Y ℝ` with spanning row-vectors `u : X → (Fin r → ℝ)`. -/
lemma exists_rank_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) :
    ∃ (u : X → Fin M.rank → ℝ) (v : Y → Fin M.rank → ℝ),
      (∀ x y, dotProduct (u x) (v y) = M x y) ∧
      (∀ w : Fin M.rank → ℝ, (∀ x, dotProduct (u x) w = 0) → w = 0) := by
  classical
  set r := M.rank
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = r := rfl
  let B : Module.Basis (Fin r) ℝ (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.range M.mulVecLin) hfin
  let u : X → Fin r → ℝ := fun x i => (B i : X → ℝ) x
  let v : Y → Fin r → ℝ := fun y =>
    B.repr ⟨M.mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩
  refine ⟨u, v, ?_, ?_⟩
  · intro x y
    have hsum := B.sum_repr ⟨M.mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩
    have hx := congr_fun (congr_arg Subtype.val hsum) x
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hx
    have hM : M.mulVecLin (Pi.single y 1) x = M x y := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hM, ← hx]
    simp only [dotProduct, u, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro w hw
    have hcomb : (∑ i : Fin r, w i • B i) = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      have hwx := hw x
      simp only [dotProduct, u] at hwx
      rw [← hwx]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hlin := B.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    funext i
    exact hlin w hcomb i

/-- Determinant of `β • I + (α - β) • w wᵀ` when `‖w‖₂² = 1` and `r ≥ 1`. -/
lemma det_rank_one_stretch {r : ℕ} (hr : 1 ≤ r) (α β : ℝ) (hβ : β ≠ 0)
    (w : Fin r → ℝ) (hw : normSq w = 1) :
    (β • (1 : Matrix (Fin r) (Fin r) ℝ) + (α - β) • Matrix.vecMulVec w w).det =
      β ^ (r - 1) * α := by
  set t : ℝ := (α - β) / β
  have hmat : β • (1 : Matrix (Fin r) (Fin r) ℝ) + (α - β) • Matrix.vecMulVec w w =
      β • ((1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec w w) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  let A : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun i _ => t * w i
  let B : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ j => w j
  have hAB : A * B = t • Matrix.vecMulVec w w := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hBA : B * A = Matrix.of fun (_ _ : Fin 1) => t := by
    ext i j
    simp only [B, A, Matrix.mul_apply, Matrix.of_apply]
    have hdot : ∑ x : Fin r, w x * (t * w x) = t * normSq w := by
      rw [normSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hdot, hw, mul_one]
  rw [← hAB, Matrix.det_one_add_mul_comm, hBA]
  have hdet1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.of fun (_ _ : Fin 1) => t).det = 1 + t := by
    simp [Matrix.det_unique]
  rw [hdet1]
  have hr' : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr', pow_succ]
  have h1t : β * (1 + t) = α := by
    simp only [t]
    field_simp [hβ]
    ring
  calc β ^ (r - 1) * β * (1 + t) = β ^ (r - 1) * (β * (1 + t)) := by ring
    _ = β ^ (r - 1) * α := by rw [h1t]

/-- Norm squared of `(β • I + (α - β) • w wᵀ) a` when `‖w‖₂² = 1`. -/
lemma normSq_rank_one_stretch {r : ℕ} (α β : ℝ) (w a : Fin r → ℝ) (hw : normSq w = 1) :
    normSq ((β • (1 : Matrix (Fin r) (Fin r) ℝ) + (α - β) • Matrix.vecMulVec w w).mulVec a) =
      β ^ 2 * normSq a + (α ^ 2 - β ^ 2) * (dotProduct a w) ^ 2 := by
  have hmul : (β • (1 : Matrix (Fin r) (Fin r) ℝ) + (α - β) • Matrix.vecMulVec w w).mulVec a =
      fun i => β * a i + (α - β) * dotProduct a w * w i := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.vecMulVec_apply, dotProduct]
    have hsum : ∑ j : Fin r, w i * w j * a j = (∑ j : Fin r, a j * w j) * w i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring
  rw [hmul, normSq]
  have hexp : ∑ i : Fin r, (β * a i + (α - β) * dotProduct a w * w i) ^ 2 =
      β ^ 2 * ∑ i : Fin r, (a i) ^ 2 +
      2 * β * (α - β) * dotProduct a w * ∑ i : Fin r, a i * w i +
      ((α - β) * dotProduct a w) ^ 2 * ∑ i : Fin r, (w i) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  have h1 : ∑ i : Fin r, (a i) ^ 2 = normSq a := rfl
  have h2 : ∑ i : Fin r, a i * w i = dotProduct a w := rfl
  have h3 : ∑ i : Fin r, (w i) ^ 2 = 1 := hw
  rw [h1, h2, h3]
  ring

/-- **John's Ellipsoid Theorem (finite symmetric polytope form)**:
Given `u : X → (Fin r → ℝ)` spanning `Fin r → ℝ` (with `r ≥ 1`), there exists an invertible
matrix `A : Matrix (Fin r) (Fin r) ℝ` such that `a x := A.mulVec (u x)` satisfies:
1. `∀ x, normSq (a x) ≤ 1`,
2. `∀ w, normSq w = 1 → ∃ x, (dotProduct (a x) w) ^ 2 ≥ 1 / (r : ℝ)`. -/
lemma exists_john_position {X : Type*} [Fintype X] {r : ℕ} (hr : 1 ≤ r)
    (u : X → Fin r → ℝ) (hspan : ∀ w : Fin r → ℝ, (∀ x, dotProduct (u x) w = 0) → w = 0) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ, IsUnit A.det ∧
      (∀ x, normSq (A.mulVec (u x)) ≤ 1) ∧
      (∀ w : Fin r → ℝ, normSq w = 1 → ∃ x, 1 / (r : ℝ) ≤ (dotProduct (A.mulVec (u x)) w) ^ 2) := by
  classical
  -- Step 1: Establish a lower bound c₀ > 0 for ∑ x, (dotProduct (u x) w)^2 on the unit sphere.
  let S : Set (Fin r → ℝ) := {w | normSq w = 1}
  have hS_closed : IsClosed S := isClosed_eq normSq_continuous continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin r => Set.Icc (-1 : ℝ) 1) := by
    intro w hw i _
    have hsq : (w i) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin r => (w j) ^ 2)
        (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      exact hle.trans (le_of_eq hw)
    exact abs_le.mp (abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
    simp [S, normSq, Pi.single_apply]
  let Φ : (Fin r → ℝ) → ℝ := fun w => ∑ x : X, (dotProduct (u x) w) ^ 2
  have hΦ_cont : Continuous Φ := by
    unfold Φ
    simp only [dotProduct]
    fun_prop
  obtain ⟨w₀, hw₀S, hw₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hΦ_cont.continuousOn
  have hc₀_pos : 0 < Φ w₀ := by
    have hnn : 0 ≤ Φ w₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases lt_or_eq_of_le hnn with hpos | heq
    · exact hpos
    · exfalso
      have hall : ∀ x, dotProduct (u x) w₀ = 0 := by
        intro x
        have hx : (dotProduct (u x) w₀) ^ 2 = 0 := by
          have hle := Finset.single_le_sum (f := fun y : X => (dotProduct (u y) w₀) ^ 2)
            (fun y _ => sq_nonneg _) (Finset.mem_univ x)
          linarith [sq_nonneg (dotProduct (u x) w₀)]
        exact sq_eq_zero_iff.mp hx
      have hw0 : w₀ = 0 := hspan w₀ hall
      have h1 : normSq w₀ = 1 := hw₀S
      rw [hw0, normSq_eq_zero.mpr rfl] at h1
      norm_num at h1
  set c₀ := Φ w₀
  have hΦ_lower : ∀ w : Fin r → ℝ, c₀ * normSq w ≤ Φ w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [normSq, Φ, dotProduct]
    · have hnw_pos : 0 < normSq w :=
        lt_of_le_of_ne (normSq_nonneg w) (Ne.symm (mt normSq_eq_zero.mp hw))
      set s := Real.sqrt (normSq w)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hnw_pos
      let w' : Fin r → ℝ := s⁻¹ • w
      have hw'S : w' ∈ S := by
        change normSq (s⁻¹ • w) = 1
        rw [normSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hnw_pos), inv_mul_cancel₀ (ne_of_gt hnw_pos)]
      have hmin : c₀ ≤ Φ w' := hw₀min hw'S
      have hΦ_scale : Φ w' = (normSq w)⁻¹ * Φ w := by
        simp only [Φ, w', dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∑ i : Fin r, u x i * (s⁻¹ * w i) = s⁻¹ * ∑ i : Fin r, u x i * w i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hnw_pos)]
      rw [hΦ_scale] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hnw_pos)
      rwa [mul_comm (normSq w)⁻¹ (Φ w), mul_assoc, inv_mul_cancel₀ (ne_of_gt hnw_pos), mul_one] at hmul
  -- Step 2: Compactness of F = {A | ∀ x, normSq (A.mulVec (u x)) ≤ 1}.
  let F : Set (Matrix (Fin r) (Fin r) ℝ) := {A | ∀ x, normSq (A.mulVec (u x)) ≤ 1}
  have hF_closed : IsClosed F := by
    have : F = ⋂ x : X, {A : Matrix (Fin r) (Fin r) ℝ | normSq (A.mulVec (u x)) ≤ 1} := by
      ext A; simp [F]
    rw [this]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    refine normSq_continuous.comp ?_
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  set R : ℝ := Real.sqrt ((Fintype.card X : ℝ) / c₀)
  have hF_sub : F ⊆ Set.pi Set.univ (fun _ : Fin r => Set.pi Set.univ (fun _ : Fin r => Set.Icc (-R) R)) := by
    intro A hA i _ j _
    have hrow : c₀ * normSq (A i) ≤ (Fintype.card X : ℝ) := by
      calc c₀ * normSq (A i) ≤ Φ (A i) := hΦ_lower (A i)
        _ = ∑ x : X, (A.mulVec (u x) i) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Matrix.mulVec, dotProduct]
            congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ ≤ ∑ x : X, normSq (A.mulVec (u x)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ => hA x
        _ = (Fintype.card X : ℝ) := by simp
    have hsq : (A i j) ^ 2 ≤ (Fintype.card X : ℝ) / c₀ := by
      have hle := Finset.single_le_sum (f := fun k : Fin r => (A i k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : normSq (A i) ≤ (Fintype.card X : ℝ) / c₀ := (le_div_iff₀' hc₀_pos).mpr hrow
      exact hle.trans h1
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    have hsqR : (A i j) ^ 2 ≤ R ^ 2 := by
      rwa [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hc₀_pos))]
    exact abs_le.mp (abs_le_of_sq_le_sq hsqR hRnn)
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  -- Step 3: Nonemptiness of F with a positive-determinant element.
  set M₀ : ℝ := 1 + ∑ x : X, normSq (u x)
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ x : X, normSq (u x) := Finset.sum_nonneg fun x _ => normSq_nonneg _
    linarith
  let A₀ : Matrix (Fin r) (Fin r) ℝ := (Real.sqrt M₀)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)
  have hA₀_mem : A₀ ∈ F := by
    intro x
    change normSq (((Real.sqrt M₀)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVec (u x)) ≤ 1
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, normSq_smul, inv_pow,
      Real.sq_sqrt (le_of_lt hM₀_pos)]
    have hle : normSq (u x) ≤ M₀ := by
      have h1 := Finset.single_le_sum (f := fun y : X => normSq (u y))
        (fun y _ => normSq_nonneg _) (Finset.mem_univ x)
      linarith
    calc M₀⁻¹ * normSq (u x) ≤ M₀⁻¹ * M₀ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hM₀_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hM₀_pos)
  have hA₀_det_pos : 0 < |A₀.det| := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hs : 0 < (Real.sqrt M₀)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hM₀_pos)
    exact abs_pos.mpr (ne_of_gt (pow_pos hs r))
  -- Step 4: Maximize |det A| over F.
  have hdet_cont : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => |A.det|) :=
    continuous_abs.comp continuous_id.matrix_det
  obtain ⟨A, hAF, hAmax⟩ := hF_compact.exists_isMaxOn ⟨A₀, hA₀_mem⟩ hdet_cont.continuousOn
  have hAdet_pos : 0 < |A.det| := lt_of_lt_of_le hA₀_det_pos (hAmax hA₀_mem)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (abs_pos.mp hAdet_pos)
  refine ⟨A, hA_unit, hAF, ?_⟩
  -- Step 5: First-order stretch variation with Bernoulli's inequality.
  intro w hw
  by_contra hcontra
  push Not at hcontra
  -- Let θ = max_x (dotProduct (A.mulVec (u x)) w)^2 < 1 / r.
  have hXne : (Finset.univ : Finset X).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : w = 0 := hspan w fun x => by
      exfalso; exact Finset.notMem_empty x (hemp ▸ Finset.mem_univ x)
    rw [hw0, normSq_eq_zero.mpr rfl] at hw
    norm_num at hw
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ
    (fun x : X => (dotProduct (A.mulVec (u x)) w) ^ 2) hXne
  set θ : ℝ := (dotProduct (A.mulVec (u x_max)) w) ^ 2
  have hθ_nn : 0 ≤ θ := sq_nonneg _
  have hθ_lt : θ < 1 / (r : ℝ) := hcontra x_max
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  -- Choose c > r - 1 with (c + 1) * θ ≤ 1.
  obtain ⟨c, hc_gt, hc_bound⟩ : ∃ c : ℝ, (r : ℝ) - 1 < c ∧ (c + 1) * θ ≤ 1 := by
    by_cases hθ0 : θ = 0
    · refine ⟨(r : ℝ), by linarith, ?_⟩
      simp [hθ0]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hθ0)
      refine ⟨1 / θ - 1, ?_, ?_⟩
      · have h1 : (r : ℝ) < 1 / θ := by
          rw [lt_div_iff₀ hθ_pos]
          have := (lt_div_iff₀ hr_pos).mp hθ_lt
          linarith
        linarith
      · have : (1 / θ - 1 + 1) * θ = 1 := by field_simp [ne_of_gt hθ_pos]; ring
        linarith
  have hc_pos : 0 < c := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  -- Choose ε ∈ (0, 1) small enough that (1 + c * ε) * (1 - (r - 1) * ε) > 1.
  set δ : ℝ := c - ((r : ℝ) - 1)
  have hδ_pos : 0 < δ := by linarith
  set ε : ℝ := min (1 / 2) (δ / (2 * c * (r : ℝ) + 1))
  have hε_pos : 0 < ε := by
    apply lt_min (by norm_num)
    apply div_pos hδ_pos
    positivity
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_small : c * ((r : ℝ) - 1) * ε < δ := by
    have hle : ε ≤ δ / (2 * c * (r : ℝ) + 1) := min_le_right _ _
    have hden : 0 < 2 * c * (r : ℝ) + 1 := by positivity
    have h1 : (2 * c * (r : ℝ) + 1) * ε ≤ δ := (le_div_iff₀' hden).mp hle
    have h2 : c * ((r : ℝ) - 1) < 2 * c * (r : ℝ) + 1 := by nlinarith
    nlinarith
  set α : ℝ := Real.sqrt (1 + c * ε)
  set β : ℝ := Real.sqrt (1 - ε)
  have h1c_pos : 0 < 1 + c * ε := by positivity
  have h1e_pos : 0 < 1 - ε := by linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1c_pos
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr h1e_pos
  let B : Matrix (Fin r) (Fin r) ℝ :=
    β • (1 : Matrix (Fin r) (Fin r) ℝ) + (α - β) • Matrix.vecMulVec w w
  -- Check B * A ∈ F.
  have hBA_mem : B * A ∈ F := by
    intro x
    rw [← Matrix.mulVec_mulVec, normSq_rank_one_stretch α β w (A.mulVec (u x)) hw]
    rw [Real.sq_sqrt (le_of_lt h1c_pos), Real.sq_sqrt (le_of_lt h1e_pos)]
    have hax : normSq (A.mulVec (u x)) ≤ 1 := hAF x
    have hdot : (dotProduct (A.mulVec (u x)) w) ^ 2 ≤ θ := hx_max x (Finset.mem_univ x)
    have hcoeff : 1 + c * ε - (1 - ε) = (c + 1) * ε := by ring
    rw [hcoeff]
    have hstep1 : (1 - ε) * normSq (A.mulVec (u x)) ≤ 1 - ε := by nlinarith
    have hstep2 : (c + 1) * ε * (dotProduct (A.mulVec (u x)) w) ^ 2 ≤ (c + 1) * ε * θ := by
      have : 0 ≤ (c + 1) * ε := by positivity
      exact mul_le_mul_of_nonneg_left hdot this
    nlinarith
  -- Check |det (B * A)| > |det A|.
  have hBdet : B.det = β ^ (r - 1) * α :=
    det_rank_one_stretch hr α β (ne_of_gt hβ_pos) w hw
  have hBdet_gt1 : 1 < B.det := by
    have hBdet_nn : 0 ≤ B.det := by rw [hBdet]; positivity
    have hsq_gt1 : 1 < (B.det) ^ 2 := by
      rw [hBdet, mul_pow, ← pow_mul, mul_comm (r - 1) 2, pow_mul,
        Real.sq_sqrt (le_of_lt h1e_pos), Real.sq_sqrt (le_of_lt h1c_pos)]
      -- Bernoulli's inequality: (1 - ε)^(r - 1) ≥ 1 - (r - 1) * ε
      have hbern : 1 + (↑(r - 1) : ℝ) * (-ε) ≤ (1 + (-ε)) ^ (r - 1) :=
        one_add_mul_le_pow (by linarith) (r - 1)
      have hcast : (↑(r - 1) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr, Nat.cast_one]
      rw [hcast] at hbern
      have hbern' : 1 - ((r : ℝ) - 1) * ε ≤ (1 - ε) ^ (r - 1) := by
        have h1 : (1 + -ε) ^ (r - 1) = (1 - ε) ^ (r - 1) := by ring
        linarith
      have hprod : 1 < (1 - ((r : ℝ) - 1) * ε) * (1 + c * ε) := by
        have : (1 - ((r : ℝ) - 1) * ε) * (1 + c * ε) - 1 =
            ε * (δ - c * ((r : ℝ) - 1) * ε) := by
          simp only [δ]; ring
        nlinarith
      exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_right hbern' (le_of_lt h1c_pos))
    nlinarith
  have hBA_det : |A.det| < |(B * A).det| := by
    rw [Matrix.det_mul, abs_mul, abs_of_pos (lt_trans zero_lt_one hBdet_gt1)]
    exact lt_mul_of_one_lt_left hAdet_pos hBdet_gt1
  exact not_lt_of_ge (hAmax hBA_mem) hBA_det

/-- **Normalized Factorization Lemma (Rothvoß 2014, Lemma 4)**:
For any `M : Matrix X Y ℝ` with entries in `{-1, +1}` (or `|M x y| = 1`) and `r = M.rank ≥ 1`,
there exist unit vectors `u : X → Fin r → ℝ` and `v : Y → Fin r → ℝ` such that:
- `∀ x, normSq (u x) = 1`,
- `∀ y, normSq (v y) = 1`,
- `∀ x y, M x y = 1 → 1 / Real.sqrt r ≤ dotProduct (u x) (v y)`,
- `∀ x y, M x y = -1 → dotProduct (u x) (v y) ≤ -(1 / Real.sqrt r)`. -/
theorem exists_unit_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (hM : ∀ x y, M x y = 1 ∨ M x y = -1) (hr : 1 ≤ M.rank) :
    ∃ (u : X → Fin M.rank → ℝ) (v : Y → Fin M.rank → ℝ),
      (∀ x, normSq (u x) = 1) ∧
      (∀ y, normSq (v y) = 1) ∧
      (∀ x y, M x y = 1 → 1 / Real.sqrt M.rank ≤ dotProduct (u x) (v y)) ∧
      (∀ x y, M x y = -1 → dotProduct (u x) (v y) ≤ -(1 / Real.sqrt M.rank)) := by
  classical
  set r := M.rank
  obtain ⟨u₀, v₀, hdot₀, hspan₀⟩ := exists_rank_factorization M
  obtain ⟨A, hAunit, hAnorm, hAdual⟩ := exists_john_position hr u₀ hspan₀
  let a : X → Fin r → ℝ := fun x => A.mulVec (u₀ x)
  let b : Y → Fin r → ℝ := fun y => (A⁻¹)ᵀ.mulVec (v₀ y)
  have hab : ∀ x y, dotProduct (a x) (b y) = M x y := by
    intro x y
    change dotProduct (A.mulVec (u₀ x)) ((A⁻¹)ᵀ.mulVec (v₀ y)) = M x y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAunit
    rw [hAA, Matrix.one_mulVec]
    exact hdot₀ x y
  have ha_le : ∀ x, normSq (a x) ≤ 1 := hAnorm
  have hb_le : ∀ y, normSq (b y) ≤ r := by
    intro y
    by_cases hby : b y = 0
    · rw [hby, normSq_eq_zero.mpr rfl]; exact Nat.cast_nonneg r
    · have hnb_pos : 0 < normSq (b y) :=
        lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hby))
      set s := Real.sqrt (normSq (b y))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hnb_pos
      let w : Fin r → ℝ := s⁻¹ • b y
      have hw : normSq w = 1 := by
        rw [normSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hnb_pos), inv_mul_cancel₀ (ne_of_gt hnb_pos)]
      obtain ⟨x, hx⟩ := hAdual w hw
      have hdot_w : (dotProduct (a x) w) ^ 2 = 1 / normSq (b y) := by
        have h1 : dotProduct (a x) w = s⁻¹ * dotProduct (a x) (b y) := by
          simp only [w, dotProduct, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hab x y, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hnb_pos)]
        rcases hM x y with h | h <;> simp [h]
      rw [hdot_w] at hx
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have := (one_div_le_one_div hr_pos hnb_pos).mp hx
      exact this
  -- Handle potentially empty X or Y? If X is nonempty and Y is nonempty, a x ≠ 0 and b y ≠ 0!
  -- Actually, if Y is empty, we can still set u x = e_0; if X is empty, v y = e_0.
  let e₀ : Fin r → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he₀ : normSq e₀ = 1 := by simp [e₀, normSq, Pi.single_apply]
  let u : X → Fin r → ℝ := fun x =>
    if a x = 0 then e₀ else (Real.sqrt (normSq (a x)))⁻¹ • a x
  let v : Y → Fin r → ℝ := fun y =>
    if b y = 0 then e₀ else (Real.sqrt (normSq (b y)))⁻¹ • b y
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [u]
    split_ifs with h
    · exact he₀
    · have hp : 0 < normSq (a x) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp h))
      rw [normSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hp), inv_mul_cancel₀ (ne_of_gt hp)]
  · intro y
    simp only [v]
    split_ifs with h
    · exact he₀
    · have hp : 0 < normSq (b y) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp h))
      rw [normSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hp), inv_mul_cancel₀ (ne_of_gt hp)]
  · intro x y hxy
    have hax : a x ≠ 0 := by
      intro h0; have := hab x y; rw [h0, zero_dotProduct, hxy] at this; norm_num at this
    have hby : b y ≠ 0 := by
      intro h0; have := hab x y; rw [h0, dotProduct_zero, hxy] at this; norm_num at this
    simp only [u, v, hax, hby, ↓reduceIte]
    have hdot : dotProduct ((Real.sqrt (normSq (a x)))⁻¹ • a x) ((Real.sqrt (normSq (b y)))⁻¹ • b y) =
        ((Real.sqrt (normSq (a x))) * (Real.sqrt (normSq (b y))))⁻¹ * M x y := by
      rw [← hab x y]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hxy, mul_one]
    have hna : 0 < Real.sqrt (normSq (a x)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hax)))
    have hnb : 0 < Real.sqrt (normSq (b y)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hby)))
    have hprod_le : Real.sqrt (normSq (a x)) * Real.sqrt (normSq (b y)) ≤ Real.sqrt r := by
      calc Real.sqrt (normSq (a x)) * Real.sqrt (normSq (b y))
          ≤ 1 * Real.sqrt r :=
            mul_le_mul (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (ha_le x))
              (Real.sqrt_le_sqrt (hb_le y)) (le_of_lt hnb) zero_le_one
        _ = Real.sqrt r := one_mul _
    rw [one_div]
    exact inv_anti₀ (mul_pos hna hnb) hprod_le
  · intro x y hxy
    have hax : a x ≠ 0 := by
      intro h0; have := hab x y; rw [h0, zero_dotProduct, hxy] at this; norm_num at this
    have hby : b y ≠ 0 := by
      intro h0; have := hab x y; rw [h0, dotProduct_zero, hxy] at this; norm_num at this
    simp only [u, v, hax, hby, ↓reduceIte]
    have hdot : dotProduct ((Real.sqrt (normSq (a x)))⁻¹ • a x) ((Real.sqrt (normSq (b y)))⁻¹ • b y) =
        ((Real.sqrt (normSq (a x))) * (Real.sqrt (normSq (b y))))⁻¹ * M x y := by
      rw [← hab x y]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hxy, mul_neg_one]
    have hna : 0 < Real.sqrt (normSq (a x)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hax)))
    have hnb : 0 < Real.sqrt (normSq (b y)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hby)))
    have hprod_le : Real.sqrt (normSq (a x)) * Real.sqrt (normSq (b y)) ≤ Real.sqrt r := by
      calc Real.sqrt (normSq (a x)) * Real.sqrt (normSq (b y))
          ≤ 1 * Real.sqrt r :=
            mul_le_mul (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (ha_le x))
              (Real.sqrt_le_sqrt (hb_le y)) (le_of_lt hnb) zero_le_one
        _ = Real.sqrt r := one_mul _
    rw [one_div, neg_le_neg_iff]
    exact inv_anti₀ (mul_pos hna hnb) hprod_le

end LogRankConjecture.JohnFactorization
