module

public import Mathlib
public import Solution.JohnFactorization

@[expose] public section

namespace LogRankConjecture.HyperplaneRounding

open MeasureTheory ProbabilityTheory Real
open scoped Matrix BigOperators ENNReal

/-- Standard `d`-dimensional Gaussian measure on `Fin d → ℝ`, as the product of `gaussianReal 0 1`. -/
noncomputable def stdGauss (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

instance stdGauss_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss
  infer_instance

/-- The `d`-dimensional standard Gaussian density `g ↦ ∏ i, gaussianPDF 0 1 (g i)`. -/
noncomputable def stdGaussDensity (d : ℕ) (g : Fin d → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin d, gaussianPDF 0 1 (g i)

private lemma lintegral_fin_prod : ∀ (d : ℕ) (f : Fin d → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ g : Fin d → ℝ, (∏ i : Fin d, f i (g i)) ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
      ∏ i : Fin d, ∫⁻ x : ℝ, f i x ∂volume
  | 0, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one]
    have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [h1, Measure.pi_pi]
    simp
  | d + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
    have hinv : ∫⁻ g : Fin (d + 1) → ℝ, (∏ i : Fin (d + 1), f i (g i))
        ∂(Measure.pi fun _ : Fin (d + 1) => (volume : Measure ℝ)) =
        ∫⁻ p : ℝ × (Fin d → ℝ), f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)
        ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin d => (volume : Measure ℝ))) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).measurableEmbedding]
      refine lintegral_congr fun g => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hinv, lintegral_prod]
    · have hmprod : Measurable fun q : Fin d → ℝ => ∏ j : Fin d, f j.succ (q j) :=
        Finset.measurable_prod Finset.univ fun (j : Fin d) _ => (hf j.succ).comp (measurable_pi_apply j)
      simp_rw [lintegral_const_mul _ hmprod]
      rw [lintegral_mul_const _ (hf 0), lintegral_fin_prod d (fun j => f j.succ) (fun j => hf j.succ),
        Fin.prod_univ_succ]
    · have hmprod : Measurable fun q : Fin d → ℝ => ∏ j : Fin d, f j.succ (q j) :=
        Finset.measurable_prod Finset.univ fun (j : Fin d) _ => (hf j.succ).comp (measurable_pi_apply j)
      exact (((hf 0).comp measurable_fst).mul (hmprod.comp measurable_snd)).aemeasurable

lemma stdGauss_eq_withDensity (d : ℕ) :
    stdGauss d = volume.withDensity (stdGaussDensity d) := by
  unfold stdGauss
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d => (volume : Measure ℝ) := rfl
  have h1 : ∫⁻ g in Set.univ.pi s, stdGaussDensity d g ∂volume =
      ∫⁻ g, ∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (g i) ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1
    funext g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      simp only [stdGaussDensity]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hg i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hg
      obtain ⟨i₀, hi₀⟩ := hg
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Set.indicator_of_notMem hi₀]
  rw [h1]
  have hmeas : ∀ i : Fin d, Measurable ((s i).indicator (gaussianPDF 0 1)) := fun i =>
    (measurable_gaussianPDF 0 1).indicator (hs i)
  rw [lintegral_fin_prod d _ hmeas]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i)]

/-- Orthogonal linear equivalences preserve `stdGauss d`. -/
lemma measurePreserving_stdGauss_of_orthogonal {d : ℕ}
    (Q : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (hQ : ∀ g, JohnFactorization.normSq (Q g) = JohnFactorization.normSq g)
    (hdet : |LinearMap.det (Q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1) :
    MeasurePreserving Q (stdGauss d) (stdGauss d) := by
  have hQ_meas : Measurable Q := Q.continuous_of_finiteDimensional.measurable
  have hQ_symm_meas : Measurable Q.symm := Q.symm.continuous_of_finiteDimensional.measurable
  -- First, Q preserves volume since |det Q| = 1.
  have hvol : MeasurePreserving Q (volume : Measure (Fin d → ℝ)) volume := by
    refine ⟨hQ_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hQ_meas hs]
    have himg : (Q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) '' (Q ⁻¹' s) = s :=
      Set.image_preimage_eq s Q.surjective
    have hhaar := Measure.addHaar_image_linearMap (volume : Measure (Fin d → ℝ))
      (Q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (Q ⁻¹' s)
    rw [himg, hdet, ENNReal.ofReal_one, one_mul] at hhaar
    exact hhaar.symm
  -- Second, stdGaussDensity d (Q g) = stdGaussDensity d g.
  have hdens : ∀ g, stdGaussDensity d (Q g) = stdGaussDensity d g := by
    intro g
    simp only [stdGaussDensity, gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero,
      mul_one, neg_div]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    congr 1
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    congr 1
    have hsum : ∀ x : Fin d → ℝ, ∑ i : Fin d, -(x i ^ 2 / 2) = -(JohnFactorization.normSq x / 2) := by
      intro x
      simp only [JohnFactorization.normSq, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum (Q g), hsum g, hQ g]
  -- Combine with stdGauss_eq_withDensity.
  refine ⟨hQ_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hQ_meas hs, stdGauss_eq_withDensity,
    withDensity_apply _ (hQ_meas hs), withDensity_apply _ hs]
  have hstep : ∫⁻ g in Q ⁻¹' s, stdGaussDensity d g ∂volume =
      ∫⁻ g in Q ⁻¹' s, stdGaussDensity d (Q g) ∂volume :=
    setLIntegral_congr_fun (hQ_meas hs) fun g _ => (hdens g).symm
  rw [hstep]
  exact hvol.setLIntegral_comp_preimage_emb Q.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (stdGaussDensity d) s

/-- Existence of an orthogonal matrix `Q : Matrix (Fin d) (Fin d) ℝ` (for `2 ≤ d`) whose first
column is `u` and whose second column is the Gram–Schmidt orthogonalization of `v` against `u`,
so that `u ⬝ᵥ (Q *ᵥ g) = g 0` and `v ⬝ᵥ (Q *ᵥ g) = (u ⬝ᵥ v) * g 0 + √(1 - (u ⬝ᵥ v)²) * g 1`. -/
lemma exists_orthogonal_align {d : ℕ} (hd : 2 ≤ d)
    (u v : Fin d → ℝ) (hu : JohnFactorization.normSq u = 1)
    (hv : JohnFactorization.normSq v = 1) :
    ∃ Q : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
      (∀ g, JohnFactorization.normSq (Q g) = JohnFactorization.normSq g) ∧
      |LinearMap.det (Q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1 ∧
      (∀ g, dotProduct u (Q g) = g ⟨0, by omega⟩) ∧
      (∀ g, dotProduct v (Q g) =
        dotProduct u v * g ⟨0, by omega⟩ +
        Real.sqrt (1 - (dotProduct u v) ^ 2) * g ⟨1, by omega⟩) := by
  classical
  -- Work in EuclideanSpace ℝ (Fin d) via WithLp.equiv 2 (Fin d → ℝ).
  let toE : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm
  let uE : EuclideanSpace ℝ (Fin d) := toE u
  let vE : EuclideanSpace ℝ (Fin d) := toE v
  have hinner : ∀ x y : Fin d → ℝ, inner ℝ (toE x) (toE y) = dotProduct x y := by
    intro x y
    simp only [toE, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hnorm_sq : ∀ x : Fin d → ℝ, ‖toE x‖ ^ 2 = JohnFactorization.normSq x := by
    intro x
    rw [← real_inner_self_eq_norm_sq, hinner, JohnFactorization.normSq_eq_dotProduct]
  have huE_norm : ‖uE‖ = 1 := by
    have : ‖uE‖ ^ 2 = 1 := by rw [hnorm_sq, hu]
    nlinarith [norm_nonneg uE]
  have hvE_norm : ‖vE‖ = 1 := by
    have : ‖vE‖ ^ 2 = 1 := by rw [hnorm_sq, hv]
    nlinarith [norm_nonneg vE]
  set α : ℝ := dotProduct u v
  have hα_inner : inner ℝ uE vE = α := hinner u v
  have hα_sq : α ^ 2 ≤ 1 := by
    have hcs := abs_real_inner_le_norm uE vE
    rw [hα_inner, huE_norm, hvE_norm, mul_one] at hcs
    nlinarith [sq_abs α, abs_nonneg α]
  set β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
  -- Construct an orthonormal basis `b` of `EuclideanSpace ℝ (Fin d)` with `b 0 = uE` and
  -- `vE = α • b 0 + β • b 1`.
  obtain ⟨b, hb0, hbv⟩ : ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      b ⟨0, by omega⟩ = uE ∧ vE = α • b ⟨0, by omega⟩ + β • b ⟨1, by omega⟩ := by
    by_cases hβ0 : β = 0
    · -- vE = α • uE (since ‖vE - α • uE‖² = 1 - α² = β² = 0)
      have hv_eq : vE = α • uE := by
        have hdiff : ‖vE - α • uE‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, huE_norm, hvE_norm, mul_one,
            inner_smul_right, real_inner_comm, hα_inner]
          nlinarith [sq_abs α]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      -- Extend {uE} to an orthonormal basis of EuclideanSpace ℝ (Fin d).
      have horth : Orthonormal ℝ (Subtype.val : ({uE} : Set (EuclideanSpace ℝ (Fin d))) → _) := by
        rw [orthonormal_iff_ite]
        intro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Set.mem_singleton_iff] at hx hy
        subst hx; subst hy
        simp [huE_norm]
      obtain ⟨s, bs, hs_sub, hbs⟩ := horth.exists_orthonormalBasis_extension
      have hcard : Fintype.card s = d := by
        have h1 := Module.finrank_eq_card_basis bs.toBasis
        rw [finrank_euclideanSpace_fin] at h1
        exact h1.symm
      have huE_mem : uE ∈ s := hs_sub (Set.mem_singleton uE)
      -- Reindex s by Fin d so that ⟨0, _⟩ maps to ⟨uE, huE_mem⟩.
      let e0 : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
      let idx0 : Fin d := e0.symm ⟨uE, huE_mem⟩
      let e : Fin d ≃ s := (Equiv.swap ⟨0, by omega⟩ idx0).trans e0
      have he0 : e ⟨0, by omega⟩ = ⟨uE, huE_mem⟩ := by
        simp [e, idx0]
      let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := bs.reindex e.symm
      refine ⟨b, ?_, ?_⟩
      · simp [b, he0, hbs]
      · simp [b, he0, hbs, hβ0, hv_eq]
    · -- β > 0: let wE = β⁻¹ • (vE - α • uE), so {uE, wE} is orthonormal.
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
      let wE : EuclideanSpace ℝ (Fin d) := β⁻¹ • (vE - α • uE)
      have hwE_orth : inner ℝ uE wE = 0 := by
        simp only [wE, inner_smul_right, inner_sub_right, hα_inner, real_inner_self_eq_norm_sq,
          huE_norm]
        ring
      have hwE_norm : ‖wE‖ = 1 := by
        have hsq : ‖wE‖ ^ 2 = 1 := by
          simp only [wE, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hβ_pos, mul_pow, inv_pow,
            norm_sub_sq_real, huE_norm, hvE_norm, inner_smul_right, real_inner_comm, hα_inner]
          have h1 : (1 : ℝ) ^ 2 - 2 * (α * α) + |α| ^ 2 * 1 ^ 2 = β ^ 2 := by nlinarith [sq_abs α]
          rw [h1, inv_mul_cancel₀ (ne_of_gt (pow_pos hβ_pos 2))]
        nlinarith [norm_nonneg wE]
      have huw_ne : uE ≠ wE := by
        intro heq
        rw [← heq, real_inner_self_eq_norm_sq, huE_norm] at hwE_orth
        norm_num at hwE_orth
      have horth : Orthonormal ℝ (Subtype.val : ({uE, wE} : Set (EuclideanSpace ℝ (Fin d))) → _) := by
        rw [orthonormal_iff_ite]
        intro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp [huE_norm]
        · simp [hwE_orth, Subtype.mk.injEq, huw_ne]
        · simp [real_inner_comm, hwE_orth, Subtype.mk.injEq, huw_ne.symm]
        · simp [hwE_norm]
      obtain ⟨s, bs, hs_sub, hbs⟩ := horth.exists_orthonormalBasis_extension
      have hcard : Fintype.card s = d := by
        have h1 := Module.finrank_eq_card_basis bs.toBasis
        rw [finrank_euclideanSpace_fin] at h1
        exact h1.symm
      have huE_mem : uE ∈ s := hs_sub (Set.mem_insert uE {wE})
      have hwE_mem : wE ∈ s := hs_sub (Set.mem_insert_of_mem uE (Set.mem_singleton wE))
      -- Build an equivalence e : Fin d ≃ s sending 0 ↦ uE and 1 ↦ wE.
      let e0 : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
      let idx0 : Fin d := e0.symm ⟨uE, huE_mem⟩
      let e1 : Fin d ≃ s := (Equiv.swap ⟨0, by omega⟩ idx0).trans e0
      have he1_0 : e1 ⟨0, by omega⟩ = ⟨uE, huE_mem⟩ := by simp [e1, idx0]
      let idx1 : Fin d := e1.symm ⟨wE, hwE_mem⟩
      have hidx1_ne : idx1 ≠ ⟨0, by omega⟩ := by
        intro h
        have h1 := congr_arg e1 h
        rw [Equiv.apply_symm_apply, he1_0] at h1
        exact huw_ne (Subtype.mk.inj h1).symm
      let e : Fin d ≃ s := (Equiv.swap ⟨1, by omega⟩ idx1).trans e1
      have he_0 : e ⟨0, by omega⟩ = ⟨uE, huE_mem⟩ := by
        have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        simp [e, Equiv.swap_apply_of_ne_of_ne h01 hidx1_ne.symm, he1_0]
      have he_1 : e ⟨1, by omega⟩ = ⟨wE, hwE_mem⟩ := by
        simp [e, idx1]
      let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := bs.reindex e.symm
      refine ⟨b, ?_, ?_⟩
      · simp [b, he_0, hbs]
      · simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, he_0, he_1, hbs]
        simp only [wE, smul_smul, mul_inv_cancel₀ hβ0, one_smul]
        abel
  -- Define Q_lin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) by Q_lin g = toE.symm (b.repr.symm (toE g)).
  let Q_lin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans
      (b.repr.symm.toLinearEquiv)).trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
  have hQ_eq : ∀ g, toE (Q_lin g) = b.repr.symm (toE g) := fun _ => rfl
  have hQ_sum : ∀ g, toE (Q_lin g) = ∑ i : Fin d, g i • b i := by
    intro g
    rw [hQ_eq]
    apply b.repr.injective
    rw [b.repr.apply_symm_apply]
    ext i
    simp [toE, map_sum, map_smul, b.repr_self, Pi.single_apply]
  have hQ_norm : ∀ g, JohnFactorization.normSq (Q_lin g) = JohnFactorization.normSq g := by
    intro g
    rw [← hnorm_sq, hQ_eq, b.repr.symm.norm_map, hnorm_sq]
  refine ⟨Q_lin, hQ_norm, ?_, ?_, ?_⟩
  · -- |det Q_lin| = 1 because Mᵀ * M = 1 where M is the matrix of Q_lin.
    let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' (Q_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    have hdet_eq : LinearMap.det (Q_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = M.det :=
      (LinearMap.det_toMatrix' _).symm
    rw [hdet_eq]
    have hMTM : Mᵀ * M = 1 := by
      ext i j
      have hcol : ∀ k, M.mulVec (Pi.single k 1) = Q_lin (Pi.single k 1) := fun k =>
        LinearMap.toMatrix'_mulVec (Q_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (Pi.single k 1)
      have hdot : (Mᵀ * M) i j = dotProduct (Q_lin (Pi.single i 1)) (Q_lin (Pi.single j 1)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi : M k i = Q_lin (Pi.single i 1) k := by
          have := congr_fun (hcol i) k
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        have hj : M k j = Q_lin (Pi.single j 1) k := by
          have := congr_fun (hcol j) k
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        rw [hi, hj]
      rw [hdot, ← hinner, hQ_eq, hQ_eq, b.repr.symm.inner_map_map, hinner]
      by_cases hij : i = j <;> simp [dotProduct, Pi.single_apply, Matrix.one_apply, hij, eq_comm]
    have hsq : M.det ^ 2 = 1 := by
      have h1 : (Mᵀ * M).det = 1 := by rw [hMTM, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      linarith [sq M.det]
    have h1 : |M.det| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg M.det]
  · intro g
    rw [← hinner, hQ_sum]
    change inner ℝ uE (∑ i : Fin d, g i • b i) = g ⟨0, by omega⟩
    rw [← hb0, inner_sum]
    have hite := orthonormal_iff_ite.mp b.orthonormal
    simp [inner_smul_right, hite]
  · intro g
    rw [← hinner, hQ_sum]
    change inner ℝ vE (∑ i : Fin d, g i • b i) = _
    have hite := orthonormal_iff_ite.mp b.orthonormal
    rw [hbv, inner_add_left, inner_smul_left, inner_smul_left, inner_sum, inner_sum]
    simp [inner_smul_right, hite]

/-- 2D radial Gaussian integral: `∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) = 1`. -/
lemma lintegral_radial_gauss :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -Real.exp (-(r ^ 2 / 2))) (x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h2 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      ring
    have h3 := h2.exp.neg
    convert h3 using 1
    ring
  have htend : Filter.Tendsto (fun r : ℝ => -Real.exp (-(r ^ 2 / 2))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ => -(r ^ 2 / 2)) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Filter.tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using h2.neg
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    hderiv (fun x hx => mul_nonneg (le_of_lt hx) (le_of_lt (Real.exp_pos _))) htend
  have hval : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2 / 2)) = 1 := by
    rw [hint]
    norm_num
  have hint_able : IntegrableOn (fun r : ℝ => r * Real.exp (-(r ^ 2 / 2))) (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      hderiv (fun x hx => mul_nonneg (le_of_lt hx) (le_of_lt (Real.exp_pos _))) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint_able
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => mul_nonneg (le_of_lt hr) (le_of_lt (Real.exp_pos _))),
    hval, ENNReal.ofReal_one]

/-- **2D Sheppard's Formula**: for `φ ∈ [0, π]`,
`((gaussianReal 0 1).prod (gaussianReal 0 1)) {(x, y) | 0 ≤ x ∧ 0 ≤ cos φ * x + sin φ * y} =
  ENNReal.ofReal ((1 / 2) * (1 - φ / π))`. -/
lemma sheppard_2d (φ : ℝ) (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ Real.cos φ * p.1 + Real.sin φ * p.2} =
      ENNReal.ofReal ((1 / 2) * (1 - φ / Real.pi)) := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ Real.cos φ * p.1 + Real.sin φ * p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  -- Express (gaussianReal 0 1).prod (gaussianReal 0 1) as volume.withDensity.
  have hprod_meas_eq : (gaussianReal 0 1).prod (gaussianReal 0 1) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [withDensity_apply _ (hs.prod ht)]
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, ← Measure.prod_restrict, lintegral_prod]
    · simp_rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
      rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1),
        gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ hs, withDensity_apply _ ht]
    · exact ((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)).aemeasurable
  have hprod_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)) S =
      ∫⁻ p : ℝ × ℝ, S.indicator (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) p ∂volume := by
    rw [hprod_meas_eq, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas]
  rw [hprod_eq, ← lintegral_comp_polarCoord_symm]
  -- Evaluate the polar integral on polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π.
  rw [polarCoord_target]
  -- Simplify the integrand on (r, θ) ∈ Ioi 0 ×ˢ Ioo (-π) π.
  set A : Set ℝ := {θ : ℝ | 0 ≤ Real.cos θ ∧ 0 ≤ Real.cos (θ - φ)}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const Real.continuous_cos.measurable).inter
      (measurableSet_le measurable_const (Real.continuous_cos.measurable.comp (measurable_id.sub measurable_const)))
  have hint_eq : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • S.indicator (fun q => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2)
        (polarCoord.symm p) ∂volume =
      (ENNReal.ofReal (2 * Real.pi)⁻¹) *
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2)))) *
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, A.indicator (fun _ => (1 : ℝ≥0∞)) θ) := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, ← Measure.prod_restrict, lintegral_prod]
    · -- First rewrite the inner integrand
      have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • S.indicator (fun q => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2)
              (polarCoord.symm (r, θ)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) *
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, A.indicator (fun _ => (1 : ℝ≥0∞)) θ := by
        intro r hr
        rw [← lintegral_const_mul _ (measurable_const.indicator hA_meas)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
        have hmem_iff : (r * Real.cos θ, r * Real.sin θ) ∈ S ↔ θ ∈ A := by
          simp only [S, A, Set.mem_ofPred_eq]
          have hr_pos : 0 < r := hr
          have h1 : 0 ≤ r * Real.cos θ ↔ 0 ≤ Real.cos θ := mul_nonneg_iff_of_pos_left hr_pos
          have h2 : Real.cos φ * (r * Real.cos θ) + Real.sin φ * (r * Real.sin θ) =
              r * Real.cos (θ - φ) := by
            rw [Real.cos_sub]; ring
          rw [h1, h2, mul_nonneg_iff_of_pos_left hr_pos]
        have hdens : gaussianPDF 0 1 (r * Real.cos θ) * gaussianPDF 0 1 (r * Real.sin θ) =
            ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) := by
          simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, neg_div]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ
            nlinarith
          have h2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
          calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.cos θ) ^ 2 / 2)) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.sin θ) ^ 2 / 2)))
              = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                (Real.exp (-((r * Real.cos θ) ^ 2 / 2)) * Real.exp (-((r * Real.sin θ) ^ 2 / 2))) := by ring
            _ = (2 * Real.pi)⁻¹ * Real.exp (-((r * Real.cos θ) ^ 2 / 2) + -((r * Real.sin θ) ^ 2 / 2)) := by
                rw [h2pi, ← Real.exp_add]
            _ = (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2 / 2)) := by
                congr 2; linarith
        rw [hsymm]
        by_cases hθ : θ ∈ A
        · have hp : (r * Real.cos θ, r * Real.sin θ) ∈ S := hmem_iff.mpr hθ
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hθ, smul_eq_mul, hdens, mul_one]
          rw [ENNReal.ofReal_mul (le_of_lt hr)]
          ring
        · have hp : (r * Real.cos θ, r * Real.sin θ) ∉ S := mt hmem_iff.mp hθ
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hθ, smul_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      simp_rw [mul_assoc]
      have hrmeas : Measurable fun r : ℝ => ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) := by
        fun_prop
      rw [lintegral_const_mul _ (hrmeas.mul_const _), lintegral_mul_const _ hrmeas]
    · have hpolar_meas : Measurable (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) :=
        (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
          (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
      exact ((measurable_fst.ennreal_ofReal).mul
        ((((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
          ((measurable_gaussianPDF 0 1).comp measurable_snd)).indicator hS_meas).comp
          hpolar_meas)).aemeasurable
  rw [hint_eq, lintegral_radial_gauss, mul_one]
  -- Now compute ∫⁻ θ in Ioo (-π) π, A.indicator 1 θ = volume (A ∩ Ioo (-π) π) = ENNReal.ofReal (π - φ).
  rw [lintegral_indicator hA_meas, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply hA_meas]
  have hvol_eq : volume (A ∩ Set.Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (Real.pi - φ) := by
    -- Show A ∩ Ioo (-π) π agrees with Ioo (φ - π/2) (π/2) up to at most 3 points (measure 0).
    have hsub1 : Set.Ioo (φ - Real.pi / 2) (Real.pi / 2) ⊆ A ∩ Set.Ioo (-Real.pi) Real.pi := by
      intro θ ⟨hlo, hhi⟩
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
      · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsub2 : A ∩ Set.Ioo (-Real.pi) Real.pi ⊆
        Set.Icc (φ - Real.pi / 2) (Real.pi / 2) ∪ {-(Real.pi / 2)} := by
      intro θ ⟨⟨hcos1, hcos2⟩, ⟨hgt, hle⟩⟩
      by_cases hneg : θ = -(Real.pi / 2)
      · exact Or.inr (Set.mem_singleton_iff.mpr hneg)
      · left
        have hθ_Icc : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor
          · by_contra hlt
            push Not at hlt
            have hneg_cos : Real.cos θ < 0 := by
              have h1 : Real.cos (-θ) < 0 :=
                Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
              rwa [Real.cos_neg] at h1
            linarith
          · by_contra hlt
            push Not at hlt
            have hneg_cos : Real.cos θ < 0 :=
              Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
            linarith
        refine ⟨?_, hθ_Icc.2⟩
        by_contra hlt
        push Not at hlt
        have hθ_gt : -(Real.pi / 2) < θ := lt_of_le_of_ne hθ_Icc.1 (Ne.symm hneg)
        have hneg_cos : Real.cos (θ - φ) < 0 := by
          have h1 : Real.cos (-(θ - φ)) < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
          rwa [Real.cos_neg] at h1
        linarith
    have hlo_vol : ENNReal.ofReal (Real.pi - φ) ≤ volume (A ∩ Set.Ioo (-Real.pi) Real.pi) := by
      calc ENNReal.ofReal (Real.pi - φ)
          = ENNReal.ofReal (Real.pi / 2 - (φ - Real.pi / 2)) := by congr 1; ring
        _ = volume (Set.Ioo (φ - Real.pi / 2) (Real.pi / 2)) := (Real.volume_Ioo).symm
        _ ≤ volume (A ∩ Set.Ioo (-Real.pi) Real.pi) := measure_mono hsub1
    have hhi_vol : volume (A ∩ Set.Ioo (-Real.pi) Real.pi) ≤ ENNReal.ofReal (Real.pi - φ) := by
      calc volume (A ∩ Set.Ioo (-Real.pi) Real.pi)
          ≤ volume (Set.Icc (φ - Real.pi / 2) (Real.pi / 2) ∪ {-(Real.pi / 2)}) := measure_mono hsub2
        _ ≤ volume (Set.Icc (φ - Real.pi / 2) (Real.pi / 2)) + volume ({-(Real.pi / 2)} : Set ℝ) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (Real.pi / 2 - (φ - Real.pi / 2)) + 0 := by
            rw [Real.volume_Icc, Real.volume_singleton]
        _ = ENNReal.ofReal (Real.pi - φ) := by rw [add_zero]; congr 1; ring
    exact le_antisymm hhi_vol hlo_vol
  rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

/-- **Sheppard's Formula in `ℝ^d` (`2 ≤ d`)**:
For unit vectors `u, v : Fin d → ℝ` with `α = u ⬝ᵥ v`,
`stdGauss d {g | 0 ≤ u ⬝ᵥ g ∧ 0 ≤ v ⬝ᵥ g} = ENNReal.ofReal ((1 / 2) * (1 - arccos α / π))`. -/
theorem sheppard_formula {d : ℕ} (hd : 2 ≤ d)
    (u v : Fin d → ℝ) (hu : JohnFactorization.normSq u = 1)
    (hv : JohnFactorization.normSq v = 1) :
    (stdGauss d).real {g : Fin d → ℝ | 0 ≤ dotProduct u g ∧ 0 ≤ dotProduct v g} =
      (1 / 2) * (1 - Real.arccos (dotProduct u v) / Real.pi) := by
  set α := dotProduct u v
  set φ := Real.arccos α
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg α
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi α
  have hα_abs : |α| ≤ 1 := by
    -- Cauchy-Schwarz via normSq (u - α • v) ≥ 0
    have h0 : 0 ≤ JohnFactorization.normSq (u - α • v) := JohnFactorization.normSq_nonneg _
    have hexp : JohnFactorization.normSq (u - α • v) = 1 - α ^ 2 := by
      simp only [JohnFactorization.normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ i : Fin d, (u i - α * v i) ^ 2 =
          ∑ i : Fin d, (u i) ^ 2 - 2 * α * ∑ i : Fin d, u i * v i + α ^ 2 * ∑ i : Fin d, (v i) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have hu' : ∑ i : Fin d, (u i) ^ 2 = 1 := hu
      have hv' : ∑ i : Fin d, (v i) ^ 2 = 1 := hv
      have huv' : ∑ i : Fin d, u i * v i = α := rfl
      rw [hu', hv', huv']
      ring
    rw [hexp] at h0
    exact abs_le_of_sq_le_sq (by linarith) zero_le_one
  have hcosφ : Real.cos φ = α := Real.cos_arccos (abs_le.mp hα_abs).1 (abs_le.mp hα_abs).2
  have hsinφ : Real.sin φ = Real.sqrt (1 - α ^ 2) := Real.sin_arccos α
  obtain ⟨Q, hQnorm, hQdet, hQu, hQv⟩ := exists_orthogonal_align hd u v hu hv
  have hmp : MeasurePreserving Q (stdGauss d) (stdGauss d) :=
    measurePreserving_stdGauss_of_orthogonal Q hQnorm hQdet
  set E : Set (Fin d → ℝ) := {g | 0 ≤ dotProduct u g ∧ 0 ≤ dotProduct v g}
  have hdot_meas : ∀ w : Fin d → ℝ, Measurable (fun g : Fin d → ℝ => dotProduct w g) := fun w =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const (hdot_meas u)).inter
      (measurableSet_le measurable_const (hdot_meas v))
  have hpre : stdGauss d E = stdGauss d (Q ⁻¹' E) := (hmp.measure_preimage hE_meas.nullMeasurableSet).symm
  -- Rewrite Q ⁻¹' E as the preimage under proj : (Fin d → ℝ) → ℝ × ℝ of S.
  let proj : (Fin d → ℝ) → ℝ × ℝ := fun g => (g ⟨0, by omega⟩, g ⟨1, by omega⟩)
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ Real.cos φ * p.1 + Real.sin φ * p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  have hQpre_eq : Q ⁻¹' E = proj ⁻¹' S := by
    ext g
    simp only [Set.mem_preimage, E, S, proj, Set.mem_ofPred_eq, hQu g, hQv g, hcosφ, hsinφ, α]
  -- MeasurePreserving proj (stdGauss d) ((gaussianReal 0 1).prod (gaussianReal 0 1))
  have hproj_meas : Measurable proj :=
    (measurable_pi_apply (⟨0, by omega⟩ : Fin d)).prodMk (measurable_pi_apply (⟨1, by omega⟩ : Fin d))
  have hproj_mp : MeasurePreserving proj (stdGauss d) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨hproj_meas, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hproj_meas (hs.prod ht)]
    have hbox : proj ⁻¹' (s ×ˢ t) =
        Set.univ.pi fun i : Fin d =>
          if i = ⟨0, by omega⟩ then s else if i = ⟨1, by omega⟩ then t else Set.univ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_prod, proj, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨h0, h1⟩ i
        split_ifs with hi0 hi1
        · subst hi0; exact h0
        · subst hi1; exact h1
        · trivial
      · intro h
        have h0 := h ⟨0, by omega⟩
        have h1 := h ⟨1, by omega⟩
        have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        simp only [↓reduceIte, hne] at h0 h1
        exact ⟨h0, h1⟩
    rw [hbox, stdGauss, Measure.pi_pi]
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d) := by
      simp [h01.symm]
    rw [← Finset.mul_prod_erase _ _ h1mem]
    have hrest : ∏ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase (⟨1, by omega⟩ : Fin d),
        gaussianReal 0 1 (if x = ⟨0, by omega⟩ then s else if x = ⟨1, by omega⟩ then t else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      rw [ite_eq_right_iff.mpr (fun h => (hx.2.1 h).elim),
          ite_eq_right_iff.mpr (fun h => (hx.1 h).elim)]
      exact measure_univ
    simp [h01.symm, hrest]
  have hmeas_E : stdGauss d E = ENNReal.ofReal ((1 / 2) * (1 - φ / Real.pi)) := by
    rw [hpre, hQpre_eq, hproj_mp.measure_preimage hS_meas.nullMeasurableSet]
    exact sheppard_2d φ hφ0 hφπ
  rw [Measure.real, hmeas_E, ENNReal.toReal_ofReal]
  have hdiv : φ / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hφπ
  linarith

/-- Lower bound for Sheppard's formula when `α ≥ 0`: `(1/2)(1 - arccos α / π) ≥ 1/4`. -/
lemma sheppard_ge_quarter {α : ℝ} (hα : 0 ≤ α) :
    (1 / 4 : ℝ) ≤ (1 / 2) * (1 - Real.arccos α / Real.pi) := by
  have harc : Real.arccos α ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hα
  have hdiv : Real.arccos α / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  linarith

/-- Upper bound for Sheppard's formula when `α ≤ 0`: `(1/2)(1 - arccos α / π) ≤ 1/4 - |α| / 7`. -/
lemma sheppard_le_quarter_sub {α : ℝ} (hα : α ≤ 0) (hα1 : -1 ≤ α) :
    (1 / 2) * (1 - Real.arccos α / Real.pi) ≤ 1 / 4 - |α| / 7 := by
  have harc : Real.pi / 2 + |α| ≤ Real.arccos α := by
    rw [abs_of_nonpos hα]
    have h1 : Real.arccos α = Real.pi / 2 - Real.arcsin α := Real.arccos_eq_pi_div_two_sub_arcsin α
    have h2 : -α ≤ Real.arcsin (-α) := by
      have hsin : Real.sin (Real.arcsin (-α)) = -α :=
        Real.sin_arcsin (by linarith) (by linarith)
      have hnn : 0 ≤ Real.arcsin (-α) := Real.arcsin_nonneg.mpr (by linarith)
      have hle := Real.sin_le hnn
      linarith
    rw [Real.arcsin_neg] at h2
    linarith
  have h2pi_lt7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hdiv1 : 1 / 2 + |α| / Real.pi ≤ Real.arccos α / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have : (1 / 2 + |α| / Real.pi) * Real.pi = Real.pi / 2 + |α| := by
      field_simp [ne_of_gt Real.pi_pos]
    linarith
  have hdiv2 : |α| / 7 ≤ |α| / (2 * Real.pi) := by
    by_cases h0 : |α| = 0
    · simp [h0]
    · have hpos : 0 < |α| := lt_of_le_of_ne (abs_nonneg α) (Ne.symm h0)
      exact div_le_div_of_nonneg_left (le_of_lt hpos) (by positivity) (le_of_lt h2pi_lt7)
  have hhalf : (1 / 2 : ℝ) * (1 - (1 / 2 + |α| / Real.pi)) = 1 / 4 - |α| / (2 * Real.pi) := by
    field_simp [ne_of_gt Real.pi_pos]
    ring
  linarith

/-- **Rothvoß (2014) Theorem 2 (Almost-Monochromatic Rectangle)**:
Let `M : Matrix X Y ℝ` have entries in `{-1, +1}` with `r = M.rank ≥ 1`, and assume at least half
the entries of `M` are `+1`. Then for any `ε ∈ (0, 1]`, setting
`T = Nat.ceil (2 * Real.sqrt r * Real.log (4 / ε))`, there exist `A : Finset X` and `B : Finset Y`
such that:
1. `((A ×ˢ B).card : ℝ) ≥ (1 / 4) * (1 / 4) ^ T * (Fintype.card X * Fintype.card Y : ℝ)`,
2. `(((A ×ˢ B).filter (fun p => M p.1 p.2 = -1)).card : ℝ) ≤ ε * ((A ×ˢ B).card : ℝ)`. -/
theorem exists_almost_monochromatic_rect {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (hM : ∀ x y, M x y = 1 ∨ M x y = -1) (hr : 1 ≤ M.rank)
    (hpos_half : (Fintype.card X * Fintype.card Y : ℝ) / 2 ≤
      ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = 1).card : ℝ))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (A : Finset X) (B : Finset Y),
      let T : ℕ := Nat.ceil (2 * Real.sqrt M.rank * Real.log (4 / ε))
      (1 / 4 : ℝ) * (1 / 4) ^ T * (Fintype.card X * Fintype.card Y : ℝ) ≤ ((A ×ˢ B).card : ℝ) ∧
      (((A ×ˢ B).filter fun p : X × Y => M p.1 p.2 = -1).card : ℝ) ≤ ε * ((A ×ˢ B).card : ℝ) := by
  classical
  set r := M.rank
  set d := r + 1
  have hd : 2 ≤ d := by omega
  obtain ⟨u₀, v₀, hu₀, hv₀, hdot_pos, hdot_neg⟩ :=
    JohnFactorization.exists_unit_factorization M hM hr
  -- Pad u₀, v₀ from Fin r → ℝ to Fin (r + 1) → ℝ by appending 0.
  let u : X → Fin d → ℝ := fun x => Fin.snoc (u₀ x) 0
  let v : Y → Fin d → ℝ := fun y => Fin.snoc (v₀ y) 0
  have hsnoc_dot : ∀ a b : Fin r → ℝ, dotProduct (Fin.snoc a 0) (Fin.snoc b 0) = dotProduct a b := by
    intro a b
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  have hu : ∀ x, JohnFactorization.normSq (u x) = 1 := fun x => by
    rw [JohnFactorization.normSq_eq_dotProduct, hsnoc_dot, ← JohnFactorization.normSq_eq_dotProduct]
    exact hu₀ x
  have hv : ∀ y, JohnFactorization.normSq (v y) = 1 := fun y => by
    rw [JohnFactorization.normSq_eq_dotProduct, hsnoc_dot, ← JohnFactorization.normSq_eq_dotProduct]
    exact hv₀ y
  -- Set T and the product probability space Ω = Fin T → (Fin d → ℝ).
  set T : ℕ := Nat.ceil (2 * Real.sqrt r * Real.log (4 / ε))
  let μ : Measure (Fin T → (Fin d → ℝ)) := Measure.pi fun _ : Fin T => stdGauss d
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  -- For each ω ∈ Ω, define A(ω), B(ω), and the score Z(ω).
  let A_of : (Fin T → (Fin d → ℝ)) → Finset X := fun ω =>
    Finset.univ.filter fun x => ∀ t : Fin T, 0 ≤ dotProduct (u x) (ω t)
  let B_of : (Fin T → (Fin d → ℝ)) → Finset Y := fun ω =>
    Finset.univ.filter fun y => ∀ t : Fin T, 0 ≤ dotProduct (v y) (ω t)
  let Q₁ : Finset (X × Y) := Finset.univ.filter fun p => M p.1 p.2 = 1
  let Qm : Finset (X × Y) := Finset.univ.filter fun p => M p.1 p.2 = -1
  let ind : X × Y → (Fin T → (Fin d → ℝ)) → ℝ := fun p ω =>
    ∏ t : Fin T, ({g : Fin d → ℝ | 0 ≤ dotProduct (u p.1) g ∧ 0 ≤ dotProduct (v p.2) g}).indicator
      (fun _ => (1 : ℝ)) (ω t)
  have hind_eq : ∀ (p : X × Y) (ω : Fin T → (Fin d → ℝ)),
      ind p ω = if p ∈ A_of ω ×ˢ B_of ω then 1 else 0 := by
    intro p ω
    simp only [ind, A_of, B_of, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · refine Finset.prod_eq_one fun t _ => ?_
      rw [Set.indicator_of_mem (show ω t ∈ {g : Fin d → ℝ | 0 ≤ dotProduct (u p.1) g ∧ 0 ≤ dotProduct (v p.2) g} from ⟨h.1 t, h.2 t⟩)]
    · have hnot : ¬ ∀ t : Fin T, 0 ≤ dotProduct (u p.1) (ω t) ∧ 0 ≤ dotProduct (v p.2) (ω t) := by
        intro hall; exact h ⟨fun t => (hall t).1, fun t => (hall t).2⟩
      push Not at hnot
      obtain ⟨t₀, ht₀⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      rw [Set.indicator_of_notMem]
      intro hmem
      linarith [ht₀ hmem.1, hmem.2]
  -- Compute the integral of ind p over μ.
  have hdot_meas : ∀ w : Fin d → ℝ, Measurable (fun g : Fin d → ℝ => dotProduct w g) := fun w =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hE_meas : ∀ p : X × Y, MeasurableSet {g : Fin d → ℝ | 0 ≤ dotProduct (u p.1) g ∧ 0 ≤ dotProduct (v p.2) g} := by
    intro p
    exact (measurableSet_le measurable_const (hdot_meas (u p.1))).inter
      (measurableSet_le measurable_const (hdot_meas (v p.2)))
  have hind_int : ∀ p : X × Y, Integrable (ind p) μ := by
    intro p
    refine Integrable.of_bound ?_ 1 ?_
    · refine Finset.aestronglyMeasurable_fun_prod _ fun t _ => ?_
      exact ((aestronglyMeasurable_const.indicator (hE_meas p)).comp_measurable (measurable_pi_apply t))
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [hind_eq]
      split_ifs <;> norm_num
  have hint_ind : ∀ p : X × Y,
      ∫ ω, ind p ω ∂μ =
        ((stdGauss d).real {g : Fin d → ℝ | 0 ≤ dotProduct (u p.1) g ∧ 0 ≤ dotProduct (v p.2) g}) ^ T := by
    intro p
    simp only [ind, μ]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [integral_indicator_const _ (hE_meas p), smul_eq_mul, mul_one]
  -- Define Z(ω) = ∑_{p ∈ Q₁} ind p ω - (1 / ε) * ∑_{p ∈ Qm} ind p ω.
  let Z : (Fin T → (Fin d → ℝ)) → ℝ := fun ω =>
    (∑ p ∈ Q₁, ind p ω) - (1 / ε) * (∑ p ∈ Qm, ind p ω)
  have hZ_eq : ∀ ω, Z ω =
      (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = 1).card : ℝ) -
      (1 / ε) * (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = -1).card : ℝ) := by
    intro ω
    simp only [Z, hind_eq]
    congr 1
    · rw [Finset.sum_boole]
      congr 1; congr 1
      ext p
      simp only [Q₁, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · congr 1
      rw [Finset.sum_boole]
      congr 1; congr 1
      ext p
      simp only [Qm, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
  have hsum_int : ∀ s : Finset (X × Y), Integrable (fun ω => ∑ p ∈ s, ind p ω) μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun ω => ∑ p ∈ insert a s, ind p ω) = fun ω => ind a ω + ∑ p ∈ s, ind p ω := by
        funext ω; exact Finset.sum_insert ha
      rw [hfun]
      exact (hind_int a).add ih
  have hsum_integral : ∀ s : Finset (X × Y),
      ∫ ω, (∑ p ∈ s, ind p ω) ∂μ = ∑ p ∈ s, ∫ ω, ind p ω ∂μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun ω => ∑ p ∈ insert a s, ind p ω) = fun ω => ind a ω + ∑ p ∈ s, ind p ω := by
        funext ω; exact Finset.sum_insert ha
      rw [hfun, integral_add (hind_int a) (hsum_int s), ih, Finset.sum_insert ha]
  have hZ_int : Integrable Z μ :=
    (hsum_int Q₁).sub ((hsum_int Qm).const_mul (1 / ε))
  -- Lower bound ∫ Z ∂μ.
  have hE_Z : (1 / 4 : ℝ) * (1 / 4) ^ T * (Fintype.card X * Fintype.card Y : ℝ) ≤ ∫ ω, Z ω ∂μ := by
    have hlin : ∫ ω, Z ω ∂μ =
        (∑ p ∈ Q₁, ∫ ω, ind p ω ∂μ) - (1 / ε) * (∑ p ∈ Qm, ∫ ω, ind p ω ∂μ) := by
      simp only [Z]
      rw [integral_sub (hsum_int Q₁) ((hsum_int Qm).const_mul (1 / ε)),
          integral_const_mul, hsum_integral Q₁, hsum_integral Qm]
    rw [hlin]
    -- Bound each term in Q₁ from below by (1/4)^T.
    have hQ₁_lo : (Q₁.card : ℝ) * (1 / 4 : ℝ) ^ T ≤ ∑ p ∈ Q₁, ∫ ω, ind p ω ∂μ := by
      calc (Q₁.card : ℝ) * (1 / 4 : ℝ) ^ T
          = ∑ _p ∈ Q₁, (1 / 4 : ℝ) ^ T := by simp [nsmul_eq_mul]
        _ ≤ ∑ p ∈ Q₁, ∫ ω, ind p ω ∂μ := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [hint_ind p, sheppard_formula hd (u p.1) (v p.2) (hu p.1) (hv p.2)]
            have hMp : M p.1 p.2 = 1 := (Finset.mem_filter.mp hp).2
            have hα : 0 ≤ dotProduct (u p.1) (v p.2) := by
              rw [hsnoc_dot]
              exact le_trans (by positivity) (hdot_pos p.1 p.2 hMp)
            exact pow_le_pow_left₀ (by norm_num) (sheppard_ge_quarter hα) T
    -- Bound each term in Qm from above by (1/4)^T * (ε / 4).
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < r by omega))
    have h1_7r : (1 / (7 * Real.sqrt r) : ℝ) < 1 / 4 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt r := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
      have : (4 : ℝ) < 7 * Real.sqrt r := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) this
    have hpow_bound : (1 / 4 - 1 / (7 * Real.sqrt r)) ^ T ≤ (1 / 4 : ℝ) ^ T * (ε / 4) := by
      have hfac : 1 / 4 - 1 / (7 * Real.sqrt r) = (1 / 4) * (1 - 4 / (7 * Real.sqrt r)) := by
        field_simp [ne_of_gt hsr_pos]
      rw [hfac, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1sub_nn : 0 ≤ 1 - 4 / (7 * Real.sqrt r) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt r := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hexp1 : 1 - 4 / (7 * Real.sqrt r) ≤ Real.exp (-(4 / (7 * Real.sqrt r))) := by
        linarith [Real.add_one_le_exp (-(4 / (7 * Real.sqrt r)))]
      calc (1 - 4 / (7 * Real.sqrt r)) ^ T
          ≤ (Real.exp (-(4 / (7 * Real.sqrt r)))) ^ T := pow_le_pow_left₀ h1sub_nn hexp1 T
        _ = Real.exp (-(T : ℝ) * (4 / (7 * Real.sqrt r))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (4 / ε)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT_ge : 2 * Real.sqrt r * Real.log (4 / ε) ≤ (T : ℝ) := Nat.le_ceil _
            have hlog_pos : 0 < Real.log (4 / ε) :=
              Real.log_pos (by rw [one_lt_div hε0]; linarith)
            have hprod : (2 * Real.sqrt r * Real.log (4 / ε)) * (4 / (7 * Real.sqrt r)) =
                (8 / 7) * Real.log (4 / ε) := by
              field_simp [ne_of_gt hsr_pos]; ring
            have hmul := mul_le_mul_of_nonneg_right hT_ge (show (0 : ℝ) ≤ 4 / (7 * Real.sqrt r) by positivity)
            rw [hprod] at hmul
            linarith
        _ = ε / 4 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hQm_hi : ∑ p ∈ Qm, ∫ ω, ind p ω ∂μ ≤ (Qm.card : ℝ) * ((1 / 4 : ℝ) ^ T * (ε / 4)) := by
      calc ∑ p ∈ Qm, ∫ ω, ind p ω ∂μ
          ≤ ∑ _p ∈ Qm, (1 / 4 : ℝ) ^ T * (ε / 4) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [hint_ind p, sheppard_formula hd (u p.1) (v p.2) (hu p.1) (hv p.2)]
            have hMp : M p.1 p.2 = -1 := (Finset.mem_filter.mp hp).2
            have hα_le : dotProduct (u p.1) (v p.2) ≤ -(1 / Real.sqrt r) := by
              rw [hsnoc_dot]; exact hdot_neg p.1 p.2 hMp
            have hα_ge : -1 ≤ dotProduct (u p.1) (v p.2) := by
              have h0 : 0 ≤ JohnFactorization.normSq (u p.1 + v p.2) := JohnFactorization.normSq_nonneg _
              have hexp : JohnFactorization.normSq (u p.1 + v p.2) =
                  2 + 2 * dotProduct (u p.1) (v p.2) := by
                simp only [JohnFactorization.normSq, Pi.add_apply]
                have h1 : ∑ i : Fin d, (u p.1 i + v p.2 i) ^ 2 =
                    ∑ i : Fin d, (u p.1 i) ^ 2 + 2 * ∑ i : Fin d, u p.1 i * v p.2 i + ∑ i : Fin d, (v p.2 i) ^ 2 := by
                  simp_rw [Finset.mul_sum]
                  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => by ring
                rw [h1]
                have hu' : ∑ i : Fin d, (u p.1 i) ^ 2 = 1 := hu p.1
                have hv' : ∑ i : Fin d, (v p.2 i) ^ 2 = 1 := hv p.2
                rw [hu', hv']
                simp only [dotProduct]; ring
              linarith
            have hshep_nn : 0 ≤ (1 / 2) * (1 - Real.arccos (dotProduct (u p.1) (v p.2)) / Real.pi) := by
              have hdiv : Real.arccos (dotProduct (u p.1) (v p.2)) / Real.pi ≤ 1 :=
                (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
              linarith
            have hshep_le : (1 / 2) * (1 - Real.arccos (dotProduct (u p.1) (v p.2)) / Real.pi) ≤
                1 / 4 - 1 / (7 * Real.sqrt r) := by
              have h1 := sheppard_le_quarter_sub (le_trans hα_le (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt r by positivity])) hα_ge
              have habs : 1 / Real.sqrt r ≤ |dotProduct (u p.1) (v p.2)| := by
                rw [abs_of_nonpos (le_trans hα_le (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt r by positivity]))]
                linarith
              have hdiv : 1 / (7 * Real.sqrt r) ≤ |dotProduct (u p.1) (v p.2)| / 7 := by
                have : 1 / (7 * Real.sqrt r) = (1 / Real.sqrt r) / 7 := by ring
                rw [this]
                exact div_le_div_of_nonneg_right habs (by norm_num)
              linarith
            exact (pow_le_pow_left₀ hshep_nn hshep_le T).trans hpow_bound
        _ = (Qm.card : ℝ) * ((1 / 4 : ℝ) ^ T * (ε / 4)) := by simp [nsmul_eq_mul]
    have hQm_le_tot : (Qm.card : ℝ) ≤ (Fintype.card X * Fintype.card Y : ℝ) := by
      have h1 : Qm.card ≤ Fintype.card (X × Y) := Finset.card_le_univ Qm
      rw [Fintype.card_prod] at h1
      exact_mod_cast h1
    have hmul_ε : (1 / ε) * ((Qm.card : ℝ) * ((1 / 4 : ℝ) ^ T * (ε / 4))) =
        (Qm.card : ℝ) * (1 / 4 : ℝ) ^ T * (1 / 4) := by
      field_simp [ne_of_gt hε0]
    have hQm_scaled : (1 / ε) * ∑ p ∈ Qm, ∫ ω, ind p ω ∂μ ≤
        (Fintype.card X * Fintype.card Y : ℝ) * (1 / 4 : ℝ) ^ T * (1 / 4) := by
      calc (1 / ε) * ∑ p ∈ Qm, ∫ ω, ind p ω ∂μ
          ≤ (1 / ε) * ((Qm.card : ℝ) * ((1 / 4 : ℝ) ^ T * (ε / 4))) :=
            mul_le_mul_of_nonneg_left hQm_hi (by positivity)
        _ = (Qm.card : ℝ) * (1 / 4 : ℝ) ^ T * (1 / 4) := hmul_ε
        _ ≤ (Fintype.card X * Fintype.card Y : ℝ) * (1 / 4 : ℝ) ^ T * (1 / 4) := by
            have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ T * (1 / 4) := by positivity
            nlinarith
    have hQ₁_scaled : (Fintype.card X * Fintype.card Y : ℝ) / 2 * (1 / 4 : ℝ) ^ T ≤
        ∑ p ∈ Q₁, ∫ ω, ind p ω ∂μ :=
      le_trans (mul_le_mul_of_nonneg_right hpos_half (by positivity)) hQ₁_lo
    linarith
  -- By probabilistic method (on probability space μ), there exists ω with Z ω ≥ bound.
  set bound : ℝ := (1 / 4 : ℝ) * (1 / 4) ^ T * (Fintype.card X * Fintype.card Y : ℝ)
  have hex : ∃ ω, bound ≤ Z ω := by
    by_contra hno
    push Not at hno
    have hdiff_int : Integrable (fun ω => bound - Z ω) μ :=
      (integrable_const bound).sub hZ_int
    have hdiff_nn : 0 ≤ fun ω => bound - Z ω := fun ω => le_of_lt (sub_pos.mpr (hno ω))
    have hdiff_le0 : ∫ ω, (bound - Z ω) ∂μ ≤ 0 := by
      rw [integral_sub (integrable_const bound) hZ_int, integral_const, probReal_univ, one_smul]
      linarith
    have hdiff_eq0 : ∫ ω, (bound - Z ω) ∂μ = 0 :=
      le_antisymm hdiff_le0 (integral_nonneg hdiff_nn)
    have hae : (fun ω => bound - Z ω) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nn hdiff_int).mp hdiff_eq0
    have hmeas0 : μ {ω | bound - Z ω ≠ 0} = 0 := ae_iff.mp hae
    have huniv : {ω | bound - Z ω ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ne_of_gt (sub_pos.mpr (hno ω))
    rw [huniv, measure_univ] at hmeas0
    exact one_ne_zero hmeas0
  obtain ⟨ω, hω⟩ := hex
  refine ⟨A_of ω, B_of ω, ?_, ?_⟩
  · rw [hZ_eq] at hω
    have hsub : (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = 1).card : ℝ) ≤
        ((A_of ω ×ˢ B_of ω).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hnn : 0 ≤ (1 / ε) * (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = -1).card : ℝ) := by
      positivity
    change bound ≤ ((A_of ω ×ˢ B_of ω).card : ℝ)
    linarith
  · rw [hZ_eq] at hω
    have hbound_nn : 0 ≤ bound := by positivity
    have hsub : (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = 1).card : ℝ) ≤
        ((A_of ω ×ˢ B_of ω).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have h1 : (1 / ε) * (((A_of ω ×ˢ B_of ω).filter fun p => M p.1 p.2 = -1).card : ℝ) ≤
        ((A_of ω ×ˢ B_of ω).card : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hε0)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hε0), one_mul] at hmul

end LogRankConjecture.HyperplaneRounding
