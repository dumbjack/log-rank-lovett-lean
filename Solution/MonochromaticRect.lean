module

public import Solution.HyperplaneRounding

@[expose] public section

/-!
# Large Monochromatic Rectangles in Low-Rank Boolean Matrices

This module proves:
1. **Gavinsky–Lovett (2014) Claim 4.1**: Every almost-monochromatic rectangle in a `±1` matrix
   of rank `s` (with at most `1 / (4s)` fraction of `-1` entries) contains a monochromatic
   subrectangle of size at least `1/8` of the original rectangle.
2. **Lovett (2016) / Rothvoß (2014) Large Monochromatic Rectangle Theorem**: Every Boolean matrix
   `f : X → Y → Bool` with `r = rank(M_f) ≥ 2` contains a monochromatic rectangle `A × B` with
   `|A| * |B| ≥ 2 ^ (-(47 * √r * log₂ r)) * |X| * |Y|`.
-/

namespace LogRankConjecture.MonochromaticRect

open scoped BigOperators Matrix

/-- Rank of a submatrix (restriction to rows `A` and columns `B`) is at most the rank of `M`. -/
lemma rank_submatrix_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) :
    (M.submatrix (fun a : A => (a : X)) (fun b : B => (b : Y))).rank ≤ M.rank := by
  classical
  let M_sub : Matrix A B ℝ := M.submatrix (fun a : A => (a : X)) (fun b : B => (b : Y))
  -- M_sub.mulVecLin = proj_A ∘ M.mulVecLin ∘ incl_B
  let projA : (X → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun v a => v a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inclB : (B → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun w y => if hy : y ∈ B then w ⟨y, hy⟩ else 0
      map_add' := fun w₁ w₂ => by ext y; by_cases hy : y ∈ B <;> simp [hy]
      map_smul' := fun c w => by ext y; by_cases hy : y ∈ B <;> simp [hy] }
  have hfac : M_sub.mulVecLin = projA.comp (M.mulVecLin.comp inclB) := by
    refine LinearMap.ext fun w => funext fun a => ?_
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, projA, inclB,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, M_sub, Matrix.submatrix_apply]
    symm
    calc ∑ y : Y, M a.1 y * (if hy : y ∈ B then w ⟨y, hy⟩ else 0)
        = ∑ y ∈ B, M a.1 y * (if hy : y ∈ B then w ⟨y, hy⟩ else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ B) fun y _ hy => ?_).symm
            simp [hy]
      _ = ∑ b : B, M a.1 b.1 * w b := by
            rw [← Finset.sum_coe_sort B (fun y => M a.1 y * if hy : y ∈ B then w ⟨y, hy⟩ else 0)]
            refine Finset.sum_congr rfl fun b _ => by simp [b.2]
  -- Now compare finrank of ranges.
  change Module.finrank ℝ (LinearMap.range M_sub.mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range M.mulVecLin)
  rw [hfac]
  calc Module.finrank ℝ (LinearMap.range (projA.comp (M.mulVecLin.comp inclB)))
      ≤ Module.finrank ℝ (LinearMap.range (M.mulVecLin.comp inclB)) := by
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le projA _
    _ ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range inclB M.mulVecLin)

/-- Every set of rows `A'` of `M` restricted to columns `B` has a spanning subset `I ⊆ A'`
of size at most `M.rank`. -/
lemma exists_spanning_rows {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℝ) (A' : Finset X) (B : Finset Y) :
    ∃ I : Finset X, I ⊆ A' ∧ I.card ≤ M.rank ∧
      ∀ x ∈ A', (fun y : B => M x y) ∈
        Submodule.span ℝ ((fun x : X => fun y : B => M x y) '' (I : Set X)) := by
  classical
  let row : X → (B → ℝ) := fun x y => M x y.1
  let W : Submodule ℝ (B → ℝ) := Submodule.span ℝ (row '' (A' : Set X))
  -- First show finrank ℝ W ≤ M.rank.
  have hW_dim : Module.finrank ℝ W ≤ M.rank := by
    let M_sub : Matrix A' B ℝ := M.submatrix (fun a : A' => (a : X)) (fun b : B => (b : Y))
    -- W is the range of M_subᵀ.mulVecLin.
    have hW_eq : W ≤ LinearMap.range M_subᵀ.mulVecLin := by
      rw [Submodule.span_le]
      rintro v ⟨x, hx, rfl⟩
      refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
      ext y
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        M_sub, Matrix.submatrix_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, row]
    calc Module.finrank ℝ W
        ≤ Module.finrank ℝ (LinearMap.range M_subᵀ.mulVecLin) := Submodule.finrank_mono hW_eq
      _ = M_subᵀ.rank := rfl
      _ = M_sub.rank := Matrix.rank_transpose M_sub
      _ ≤ M.rank := rank_submatrix_le M A' B
  -- Extract a basis of W consisting of elements of `row '' A'`.
  obtain ⟨S, hS_sub, hS_span, hS_indep⟩ := exists_linearIndependent ℝ (row '' (A' : Set X))
  have hS_fin : S.Finite := ((A'.finite_toSet.image row).subset hS_sub)
  -- For each v ∈ S, pick a preimage x ∈ A' with row x = v.
  have hpre : ∀ v ∈ S, ∃ x ∈ A', row x = v := fun v hv => hS_sub hv
  choose pre hpre_mem hpre_eq using hpre
  let I : Finset X := hS_fin.toFinset.attach.image fun v => pre v.1 (hS_fin.mem_toFinset.mp v.2)
  have hI_sub : I ⊆ A' := by
    intro x hx
    simp only [I, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact hpre_mem v (hS_fin.mem_toFinset.mp hv)
  have hI_card : I.card ≤ M.rank := by
    have h1 : I.card ≤ hS_fin.toFinset.card := by
      calc I.card ≤ hS_fin.toFinset.attach.card := Finset.card_image_le
        _ = hS_fin.toFinset.card := Finset.card_attach
    -- hS_fin.toFinset.card ≤ Module.finrank ℝ W since S is linearly independent in W.
    have h2 : hS_fin.toFinset.card ≤ Module.finrank ℝ W := by
      let f : hS_fin.toFinset → W := fun v =>
        ⟨v.1, Submodule.subset_span (hS_sub (hS_fin.mem_toFinset.mp v.2))⟩
      have hf_indep : LinearIndependent ℝ f := by
        have hcomp : (W.subtype ∘ f) = fun v : hS_fin.toFinset => (v : B → ℝ) := rfl
        have hli : LinearIndependent ℝ (fun v : hS_fin.toFinset => (v : B → ℝ)) := by
          have heq : (fun v : hS_fin.toFinset => (v : B → ℝ)) =
              (fun v : S => (v : B → ℝ)) ∘ (fun v : hS_fin.toFinset => ⟨v.1, hS_fin.mem_toFinset.mp v.2⟩) := rfl
          rw [heq]
          exact hS_indep.comp _ fun a b hab => Subtype.ext (congrArg (Subtype.val : S → B → ℝ) hab)
        exact LinearIndependent.of_comp W.subtype hli
      have hcard_le := hf_indep.fintype_card_le_finrank
      simpa using hcard_le
    omega
  refine ⟨I, hI_sub, hI_card, ?_⟩
  intro x hx
  have hxW : row x ∈ Submodule.span ℝ (row '' (A' : Set X)) := Submodule.subset_span ⟨x, hx, rfl⟩
  rw [← hS_span] at hxW
  refine Submodule.span_mono ?_ hxW
  intro v hv
  refine ⟨pre v hv, ?_, hpre_eq v hv⟩
  simp only [Finset.mem_coe, I, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨v, hS_fin.mem_toFinset.mpr hv, rfl⟩

/-- **Gavinsky–Lovett (2014) Claim 4.1**:
If `M : Matrix X Y ℝ` has entries in `{-1, +1}` with `s = M.rank ≥ 1`, and a rectangle `A × B`
has at most `1 / (4s)` fraction of `-1` entries, then `A × B` contains a monochromatic subrectangle
`A'' × B'` with `|A''| * |B'| ≥ (1 / 8) * |A| * |B|`. -/
theorem monochromatic_of_almost_monochromatic {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (hM : ∀ x y, M x y = 1 ∨ M x y = -1) (hs : 1 ≤ M.rank)
    (A : Finset X) (B : Finset Y)
    (halmost : (((A ×ˢ B).filter fun p => M p.1 p.2 = -1).card : ℝ) ≤
      (1 / (4 * (M.rank : ℝ))) * ((A ×ˢ B).card : ℝ)) :
    ∃ (A'' : Finset X) (B' : Finset Y) (c : ℝ),
      A'' ⊆ A ∧ B' ⊆ B ∧ (c = 1 ∨ c = -1) ∧
      (∀ x ∈ A'', ∀ y ∈ B', M x y = c) ∧
      (1 / 8 : ℝ) * ((A ×ˢ B).card : ℝ) ≤ ((A'' ×ˢ B').card : ℝ) := by
  classical
  set s := M.rank
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  -- Handle empty B trivially.
  by_cases hB0 : B.card = 0
  · refine ⟨A, B, 1, Finset.Subset.rfl, Finset.Subset.rfl, Or.inl rfl, ?_, ?_⟩
    · intro _ _ y hy
      exfalso; exact Finset.notMem_empty y (Finset.card_eq_zero.mp hB0 ▸ hy)
    · simp [Finset.card_product, hB0]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by positivity
  -- Step 1: Define good rows A' with at most |B| / (2s) entries equal to -1.
  let badCols : X → Finset Y := fun x => B.filter fun y => M x y = -1
  let A' : Finset X := A.filter fun x => ((badCols x).card : ℝ) ≤ (B.card : ℝ) / (2 * (s : ℝ))
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  -- Markov's inequality: |A'| ≥ |A| / 2.
  have hA'_card : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
    let Abad : Finset X := A.filter fun x => ¬ (((badCols x).card : ℝ) ≤ (B.card : ℝ) / (2 * (s : ℝ)))
    have hpart : A'.card + Abad.card = A.card := by
      simp only [A', Abad, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ x ∈ A, ((if ((badCols x).card : ℝ) ≤ (B.card : ℝ) / (2 * (s : ℝ)) then 1 else 0) +
              (if ¬ ((badCols x).card : ℝ) ≤ (B.card : ℝ) / (2 * (s : ℝ)) then 1 else 0))
          = ∑ _x ∈ A, 1 := Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
        _ = A.card := by simp
    have hsum_bad : ∑ x ∈ A, ((badCols x).card : ℝ) =
        (((A ×ˢ B).filter fun p => M p.1 p.2 = -1).card : ℝ) := by
      have hnat : ∑ x ∈ A, (badCols x).card = ((A ×ˢ B).filter fun p => M p.1 p.2 = -1).card := by
        rw [Finset.card_filter]
        calc ∑ x ∈ A, (badCols x).card
            = ∑ x ∈ A, ∑ y ∈ B, if M x y = -1 then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
          _ = ∑ p ∈ A ×ˢ B, if M p.1 p.2 = -1 then 1 else 0 := by
                rw [Finset.sum_product]
      exact_mod_cast hnat
    have hmarkov : (Abad.card : ℝ) * ((B.card : ℝ) / (2 * (s : ℝ))) ≤
        (((A ×ˢ B).filter fun p => M p.1 p.2 = -1).card : ℝ) := by
      calc (Abad.card : ℝ) * ((B.card : ℝ) / (2 * (s : ℝ)))
          = ∑ _x ∈ Abad, ((B.card : ℝ) / (2 * (s : ℝ))) := by simp [nsmul_eq_mul]
        _ ≤ ∑ x ∈ Abad, ((badCols x).card : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hgt := (Finset.mem_filter.mp hx).2
            linarith
        _ ≤ ∑ x ∈ A, ((badCols x).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (((A ×ˢ B).filter fun p => M p.1 p.2 = -1).card : ℝ) := hsum_bad
    have hprod_card : ((A ×ˢ B).card : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
      rw [Finset.card_product]; push_cast; rfl
    have hAbad_le : (Abad.card : ℝ) ≤ (A.card : ℝ) / 2 := by
      have h1 : (Abad.card : ℝ) * ((B.card : ℝ) / (2 * (s : ℝ))) ≤
          (1 / (4 * (s : ℝ))) * ((A.card : ℝ) * (B.card : ℝ)) := by
        rw [← hprod_card]; exact le_trans hmarkov halmost
      have h2 : (B.card : ℝ) / (2 * (s : ℝ)) > 0 := by positivity
      have h3 : (1 / (4 * (s : ℝ))) * ((A.card : ℝ) * (B.card : ℝ)) =
          ((A.card : ℝ) / 2) * ((B.card : ℝ) / (2 * (s : ℝ))) := by
        field_simp [ne_of_gt hs_pos]; ring
      rw [h3] at h1
      exact le_of_mul_le_mul_right h1 h2
    have hpartR : (A'.card : ℝ) + (Abad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
    linarith
  -- Step 2: Pick a spanning subset I ⊆ A' of rows on B with |I| ≤ s.
  obtain ⟨I, hI_sub, hI_card, hI_span⟩ := exists_spanning_rows M A' B
  -- Step 3: Define B' = {y ∈ B | ∀ x ∈ I, M x y = 1}.
  let B' : Finset Y := B.filter fun y => ∀ x ∈ I, M x y = 1
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  -- Union bound: |B'| ≥ |B| / 2.
  have hB'_card : (B.card : ℝ) / 2 ≤ (B'.card : ℝ) := by
    let Bbad : Finset Y := B.filter fun y => ¬ (∀ x ∈ I, M x y = 1)
    have hpart : B'.card + Bbad.card = B.card := by
      simp only [B', Bbad, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ y ∈ B, ((if ∀ x ∈ I, M x y = 1 then 1 else 0) +
              (if ¬ ∀ x ∈ I, M x y = 1 then 1 else 0))
          = ∑ _y ∈ B, 1 := Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
        _ = B.card := by simp
    have hBbad_sub : Bbad ⊆ I.biUnion badCols := by
      intro y hy
      simp only [Bbad, Finset.mem_filter, not_forall] at hy
      obtain ⟨hyB, x, hxI, hne⟩ := hy
      refine Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_filter.mpr ⟨hyB, ?_⟩⟩
      rcases hM x y with h1 | hm1
      · exact (hne h1).elim
      · exact hm1
    have hBbad_card : (Bbad.card : ℝ) ≤ (B.card : ℝ) / 2 := by
      calc (Bbad.card : ℝ)
          ≤ ((I.biUnion badCols).card : ℝ) := by exact_mod_cast Finset.card_le_card hBbad_sub
        _ ≤ ∑ x ∈ I, ((badCols x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ I, ((B.card : ℝ) / (2 * (s : ℝ))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact (Finset.mem_filter.mp (hI_sub hx)).2
        _ = (I.card : ℝ) * ((B.card : ℝ) / (2 * (s : ℝ))) := by simp [nsmul_eq_mul]
        _ ≤ (s : ℝ) * ((B.card : ℝ) / (2 * (s : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hI_card
        _ = (B.card : ℝ) / 2 := by field_simp [ne_of_gt hs_pos]
    have hpartR : (B'.card : ℝ) + (Bbad.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hpart
    linarith
  -- Step 4: Every row x ∈ A' is constant on B' (all +1 or all -1).
  have hrow_const : ∀ x ∈ A', (∀ y ∈ B', M x y = 1) ∨ (∀ y ∈ B', M x y = -1) := by
    intro x hx
    by_cases hB'ne : B'.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hB'ne
      have hspan_x := hI_span x hx
      -- Any vector in span {row i | i ∈ I} is constant on B' because every row i (i ∈ I) is 1 on B'.
      have hconst_on_B' : ∀ v ∈ Submodule.span ℝ ((fun i : X => fun y : B => M i y.1) '' (I : Set X)),
          ∀ y₁ : B, y₁.1 ∈ B' → ∀ y₂ : B, y₂.1 ∈ B' → v y₁ = v y₂ := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, hi, rfl⟩ y₁ hy₁ y₂ hy₂
          have h1 : M i y₁.1 = 1 := (Finset.mem_filter.mp hy₁).2 i hi
          have h2 : M i y₂.1 = 1 := (Finset.mem_filter.mp hy₂).2 i hi
          dsimp only
          rw [h1, h2]
        · intro _ _ _ _; rfl
        · intro u v _ _ hu hv y₁ hy₁ y₂ hy₂
          simp only [Pi.add_apply, hu y₁ hy₁ y₂ hy₂, hv y₁ hy₁ y₂ hy₂]
        · intro c u _ hu y₁ hy₁ y₂ hy₂
          simp only [Pi.smul_apply, hu y₁ hy₁ y₂ hy₂]
      rcases hM x y₀ with h1 | hm1
      · left
        intro y hy
        have heq := hconst_on_B' _ hspan_x ⟨y, hB'_sub hy⟩ hy ⟨y₀, hB'_sub hy₀⟩ hy₀
        simpa [h1] using heq
      · right
        intro y hy
        have heq := hconst_on_B' _ hspan_x ⟨y, hB'_sub hy⟩ hy ⟨y₀, hB'_sub hy₀⟩ hy₀
        simpa [hm1] using heq
    · left
      intro y hy
      exfalso; exact hB'ne ⟨y, hy⟩
  -- Step 5: Partition A' into A'_pos and A'_neg; pick the larger one.
  let A'_pos : Finset X := A'.filter fun x => ∀ y ∈ B', M x y = 1
  let A'_neg : Finset X := A'.filter fun x => ∀ y ∈ B', M x y = -1
  have hcover : A' ⊆ A'_pos ∪ A'_neg := by
    intro x hx
    rcases hrow_const x hx with h1 | hm1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm1⟩)
  have hsum_card : A'.card ≤ A'_pos.card + A'_neg.card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  have hmax_case : (A.card : ℝ) / 4 ≤ (A'_pos.card : ℝ) ∨ (A.card : ℝ) / 4 ≤ (A'_neg.card : ℝ) := by
    have hsumR : (A'.card : ℝ) ≤ (A'_pos.card : ℝ) + (A'_neg.card : ℝ) := by exact_mod_cast hsum_card
    by_contra hnot
    push Not at hnot
    linarith
  rcases hmax_case with hpos | hneg
  · refine ⟨A'_pos, B', 1, (Finset.filter_subset _ _).trans hA'_sub, hB'_sub, Or.inl rfl, ?_, ?_⟩
    · intro x hx y hy; exact (Finset.mem_filter.mp hx).2 y hy
    · simp only [Finset.card_product, Nat.cast_mul]
      have h1 : ((A.card : ℝ) / 4) * ((B.card : ℝ) / 2) ≤ (A'_pos.card : ℝ) * (B'.card : ℝ) :=
        mul_le_mul hpos hB'_card (by positivity) (by positivity)
      linarith
  · refine ⟨A'_neg, B', -1, (Finset.filter_subset _ _).trans hA'_sub, hB'_sub, Or.inr rfl, ?_, ?_⟩
    · intro x hx y hy; exact (Finset.mem_filter.mp hx).2 y hy
    · simp only [Finset.card_product, Nat.cast_mul]
      have h1 : ((A.card : ℝ) / 4) * ((B.card : ℝ) / 2) ≤ (A'_neg.card : ℝ) * (B'.card : ℝ) :=
        mul_le_mul hneg hB'_card (by positivity) (by positivity)
      linarith

/-- Rank of `A + B` is at most `A.rank + B.rank`. -/
lemma rank_add_le {X Y : Type*} [Fintype X] [Fintype Y] (A B : Matrix X Y ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank ℝ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + Module.finrank ℝ (LinearMap.range B.mulVecLin)
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro v ⟨w, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  calc Module.finrank ℝ (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank ℝ (↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin)) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) +
        Module.finrank ℝ (LinearMap.range B.mulVecLin) := by
        linarith [Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)]

/-- Rank of the all-ones matrix is at most `1`. -/
lemma rank_all_ones_le_one {X Y : Type*} [Fintype X] [Fintype Y] :
    (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)).rank ≤ 1 := by
  let J : Matrix X Y ℝ := Matrix.of fun _ _ => 1
  change Module.finrank ℝ (LinearMap.range J.mulVecLin) ≤ 1
  have hle : LinearMap.range J.mulVecLin ≤ Submodule.span ℝ {fun _ : X => (1 : ℝ)} := by
    rintro v ⟨w, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ y : Y, w y, ?_⟩
    ext x
    simp [J, Matrix.mulVec, dotProduct]
  calc Module.finrank ℝ (LinearMap.range J.mulVecLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ {fun _ : X => (1 : ℝ)}) := Submodule.finrank_mono hle
    _ ≤ 1 := (finrank_span_le_card _).trans (by simp)

/-- Rank of a scalar multiple `c • A` is at most `A.rank`. -/
lemma rank_smul_le {X Y : Type*} [Fintype X] [Fintype Y] (c : ℝ) (A : Matrix X Y ℝ) :
    (c • A).rank ≤ A.rank := by
  change Module.finrank ℝ (LinearMap.range (c • A).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  refine Submodule.finrank_mono ?_
  rintro v ⟨w, rfl⟩
  refine ⟨c • w, ?_⟩
  simp

/-- Rank of `-A` equals rank of `A`. -/
lemma rank_neg {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) :
    (-A).rank = A.rank := by
  refine le_antisymm ?_ ?_
  · have h : -A = (-1 : ℝ) • A := by ext i j; simp
    rw [h]; exact rank_smul_le (-1) A
  · have h : A = (-1 : ℝ) • (-A) := by ext i j; simp
    conv_lhs => rw [h]
    exact rank_smul_le (-1) (-A)

/-- **Lovett (2016) / Rothvoß (2014) Large Monochromatic Rectangle Theorem**:
For any Boolean function `f : X → Y → Bool` on finite nonempty types `X, Y` whose `{0, 1}`
communication matrix `M_f` has `r = M_f.rank ≥ 2`, there exists a monochromatic rectangle
`A × B` with `|A| * |B| ≥ 2 ^ (-(47 * √r * log₂ r)) * |X| * |Y|`. -/
theorem exists_monochromatic_rect {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool)
    (hX : Nonempty X) (hY : Nonempty Y)
    (hr : 2 ≤ (Matrix.of fun x y => if f x y then (1 : ℝ) else 0).rank) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      (2 : ℝ) ^ (-(47 * Real.sqrt (Matrix.of fun x y => if f x y then (1 : ℝ) else 0).rank *
        Real.logb 2 (Matrix.of fun x y => if f x y then (1 : ℝ) else 0).rank)) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ((A.card : ℝ) * (B.card : ℝ)) := by
  classical
  let Mf : Matrix X Y ℝ := Matrix.of fun x y => if f x y then (1 : ℝ) else 0
  set r := Mf.rank
  have hr2 : 2 ≤ r := hr
  -- Define ±1 sign matrix S = 2 • Mf - J.
  let S : Matrix X Y ℝ := Matrix.of fun x y => if f x y then (1 : ℝ) else -1
  have hS_pm : ∀ x y, S x y = 1 ∨ S x y = -1 := by
    intro x y; simp only [S, Matrix.of_apply]; split_ifs <;> simp
  have hS_eq : S = (2 : ℝ) • Mf + (-1 : ℝ) • (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) := by
    ext x y; simp only [S, Mf, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  have hS_rank_le : S.rank ≤ r + 1 := by
    rw [hS_eq]
    calc ((2 : ℝ) • Mf + (-1 : ℝ) • (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ))).rank
        ≤ ((2 : ℝ) • Mf).rank + ((-1 : ℝ) • (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ))).rank :=
          rank_add_le _ _
      _ ≤ Mf.rank + (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)).rank :=
          add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
      _ ≤ r + 1 := Nat.add_le_add_left rank_all_ones_le_one r
  have hS_rank_ge : 1 ≤ S.rank := by
    obtain ⟨x₀⟩ := hX
    obtain ⟨y₀⟩ := hY
    by_contra h0
    have hr0 : S.rank = 0 := by omega
    have hv : S.mulVec (Pi.single y₀ 1) = 0 := by
      have hmem : S.mulVec (Pi.single y₀ 1) ∈ LinearMap.range S.mulVecLin := ⟨Pi.single y₀ 1, rfl⟩
      have hbot : LinearMap.range S.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have hval := congr_fun hv x₀
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hval
    rcases hS_pm x₀ y₀ with h1 | hm1 <;> linarith
  -- Choose M = S or M = -S so that at least half the entries of M are +1.
  let Qpos : Finset (X × Y) := Finset.univ.filter fun p => S p.1 p.2 = 1
  let Qneg : Finset (X × Y) := Finset.univ.filter fun p => S p.1 p.2 = -1
  have hQsum : Qpos.card + Qneg.card = Fintype.card X * Fintype.card Y := by
    have h1 : Qneg = Finset.univ.filter fun p => ¬ (S p.1 p.2 = 1) := by
      ext p; simp only [Qneg, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hS_pm p.1 p.2 with h | h <;> simp [h] <;> norm_num
    rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
      Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_prod]
  -- Pick sign σ ∈ {1, -1} so that M = σ • S has at least half +1 entries.
  have hhalf_either :
      ((Fintype.card X * Fintype.card Y : ℝ) / 2 ≤ (Qpos.card : ℝ)) ∨
      ((Fintype.card X * Fintype.card Y : ℝ) / 2 ≤ (Qneg.card : ℝ)) := by
    have hsumR : (Qpos.card : ℝ) + (Qneg.card : ℝ) = (Fintype.card X * Fintype.card Y : ℝ) := by
      exact_mod_cast hQsum
    by_contra hnot; push Not at hnot; linarith
  -- Helper that applies HyperplaneRounding + Gavinsky–Lovett to any M ∈ {S, -S}.
  have hmain : ∀ (M : Matrix X Y ℝ),
      (∀ x y, M x y = 1 ∨ M x y = -1) →
      M.rank = S.rank →
      (∀ x y, M x y = S x y) ∨ (∀ x y, M x y = -S x y) →
      (Fintype.card X * Fintype.card Y : ℝ) / 2 ≤
        ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = 1).card : ℝ) →
      ∃ (A : Finset X) (B : Finset Y) (b : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
        (2 : ℝ) ^ (-(47 * Real.sqrt r * Real.logb 2 r)) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        ((A.card : ℝ) * (B.card : ℝ)) := by
    intro M hM_pm hM_rank hM_sign hM_half
    set s := M.rank
    have hs1 : 1 ≤ s := by omega
    have hs_le : s ≤ r + 1 := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    let ε : ℝ := 1 / (4 * (s : ℝ))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      simp only [ε]
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith
    obtain ⟨A, B, hAB_size, hAB_err⟩ :=
      HyperplaneRounding.exists_almost_monochromatic_rect M hM_pm hs1 hM_half ε hε0 hε1
    obtain ⟨A', B', c, _, _, hc_pm, hmono, hA'B'_size⟩ :=
      monochromatic_of_almost_monochromatic M hM_pm hs1 A B hAB_err
    -- Recover Boolean value b from c and hM_sign.
    have hbool : ∃ b : Bool, ∀ x ∈ A', ∀ y ∈ B', f x y = b := by
      rcases hM_sign with hpos_sign | hneg_sign
      · rcases hc_pm with rfl | rfl
        · refine ⟨true, fun x hx y hy => ?_⟩
          have h1 : S x y = 1 := by rw [← hpos_sign x y]; exact hmono x hx y hy
          simp only [S, Matrix.of_apply] at h1
          cases hfx : f x y <;> simp [hfx] at h1 ⊢; norm_num at h1
        · refine ⟨false, fun x hx y hy => ?_⟩
          have h1 : S x y = -1 := by rw [← hpos_sign x y]; exact hmono x hx y hy
          simp only [S, Matrix.of_apply] at h1
          cases hfx : f x y <;> simp [hfx] at h1 ⊢; norm_num at h1
      · rcases hc_pm with rfl | rfl
        · refine ⟨false, fun x hx y hy => ?_⟩
          have h1 : S x y = -1 := by linarith [hneg_sign x y, hmono x hx y hy]
          simp only [S, Matrix.of_apply] at h1
          cases hfx : f x y <;> simp [hfx] at h1 ⊢; norm_num at h1
        · refine ⟨true, fun x hx y hy => ?_⟩
          have h1 : S x y = 1 := by linarith [hneg_sign x y, hmono x hx y hy]
          simp only [S, Matrix.of_apply] at h1
          cases hfx : f x y <;> simp [hfx] at h1 ⊢; norm_num at h1
    obtain ⟨b, hb⟩ := hbool
    refine ⟨A', B', b, hb, ?_⟩
    -- Bound (1/8) * (1/4) * (1/4)^T ≥ 2^(-(47 * √r * log₂ r)).
    set T : ℕ := Nat.ceil (2 * Real.sqrt s * Real.log (4 / ε))
    have h4div : 4 / ε = 16 * (s : ℝ) := by
      simp only [ε]; field_simp [ne_of_gt hs_pos]; ring
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge1 : 1 ≤ Real.logb 2 (r : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hrR
    have hsqrtr_ge1 : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hsr_ge1 : 1 ≤ Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by
      nlinarith
    -- Bound √s ≤ 2 √r.
    have hsqrt_s : Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      have hs_le_4r : (s : ℝ) ≤ 4 * (r : ℝ) := by
        have : (s : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hs_le
        linarith
      calc Real.sqrt (s : ℝ) ≤ Real.sqrt (4 * (r : ℝ)) := Real.sqrt_le_sqrt hs_le_4r
        _ = Real.sqrt 4 * Real.sqrt (r : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (r : ℝ) := by
            have : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
    -- Bound log(16 s) ≤ 5 * logb 2 r.
    have hlog_16s : Real.log (16 * (s : ℝ)) ≤ 5 * Real.logb 2 (r : ℝ) := by
      have h16s_le : 16 * (s : ℝ) ≤ (r : ℝ) ^ 6 := by
        have hs_le' : (s : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hs_le
        have hr5 : (32 : ℝ) ≤ (r : ℝ) ^ 5 := by
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hrR 5
        nlinarith
      have hlog_le : Real.log (16 * (s : ℝ)) ≤ 6 * Real.log (r : ℝ) := by
        calc Real.log (16 * (s : ℝ))
            ≤ Real.log ((r : ℝ) ^ 6) := Real.log_le_log (by positivity) h16s_le
          _ = 6 * Real.log (r : ℝ) := by rw [Real.log_pow]; ring
      have hlogr_eq : Real.log (r : ℝ) = Real.log 2 * Real.logb 2 (r : ℝ) := by
        rw [Real.logb]; field_simp [ne_of_gt hlog2_pos]
      have h6log2 : 6 * Real.log 2 ≤ 5 := by
        linarith [Real.log_two_lt_d9]
      rw [hlogr_eq] at hlog_le
      nlinarith
    -- Bound T ≤ 21 * √r * logb 2 r.
    have hT_le : (T : ℝ) ≤ 21 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by
      have hlog16s_nn : 0 ≤ Real.log (16 * (s : ℝ)) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith
      have hceil_lt : (T : ℝ) < 2 * Real.sqrt (s : ℝ) * Real.log (4 / ε) + 1 :=
        Nat.ceil_lt_add_one (by rw [h4div]; positivity)
      rw [h4div] at hceil_lt
      have hprod_le : 2 * Real.sqrt (s : ℝ) * Real.log (16 * (s : ℝ)) ≤
          20 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) := by
        have h2 : 2 * Real.sqrt (s : ℝ) ≤ 4 * Real.sqrt (r : ℝ) := by linarith
        nlinarith [Real.sqrt_nonneg (r : ℝ)]
      linarith
    -- Now compare 2 ^ (-(47 * √r * logb 2 r)) ≤ (1/8) * (1/4) * (1/4)^T.
    have hexp_bound : (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) ≤
        (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ T) := by
      have hrhs : (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ T) =
          (2 : ℝ) ^ (-(5 + 2 * (T : ℝ))) := by
        rw [show (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ T) =
            ((2 : ℝ) ^ (5 + 2 * T))⁻¹ by
          rw [pow_add, pow_mul, mul_inv, show (2 : ℝ) ^ 2 = 4 by norm_num,
            show (2 : ℝ) ^ 5 = 32 by norm_num, one_div, one_div, inv_pow]
          ring]
        rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
        push_cast
        rfl
      rw [hrhs]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hA'B'_card : ((A' ×ˢ B').card : ℝ) = (A'.card : ℝ) * (B'.card : ℝ) := by
      rw [Finset.card_product]; push_cast; rfl
    rw [← hA'B'_card]
    calc (2 : ℝ) ^ (-(47 * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ))) *
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
        ≤ (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ T) *
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_bound (by positivity)
      _ = (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ T *
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by ring
      _ ≤ (1 / 8 : ℝ) * ((A ×ˢ B).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left hAB_size (by norm_num)
      _ ≤ ((A' ×ˢ B').card : ℝ) := hA'B'_size
  rcases hhalf_either with hpos | hneg
  · exact hmain S hS_pm rfl (Or.inl fun _ _ => rfl) hpos
  · refine hmain (-S) (fun x y => ?_) (rank_neg S) (Or.inr fun _ _ => rfl) ?_
    · simp only [Matrix.neg_apply]
      rcases hS_pm x y with h | h <;> simp [h]
    · have hfilt : (Finset.univ.filter fun p : X × Y => (-S) p.1 p.2 = 1) = Qneg := by
        ext p
        simp only [Qneg, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.neg_apply,
          neg_eq_iff_eq_neg]
      rw [hfilt]; exact hneg

end LogRankConjecture.MonochromaticRect
