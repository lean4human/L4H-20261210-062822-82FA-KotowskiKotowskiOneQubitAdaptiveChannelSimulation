import Target
import Mathlib

open Matrix Polynomial Classical

namespace OneQubitObstruction

theorem nonzero_evaluation_count {m : Type*} [Fintype m] (p : ℂ[X])
    (hp : p ≠ 0) (xs : m → ℂ) (hinj : Function.Injective xs) :
    Fintype.card {i : m // p.eval (xs i) = 0} ≤ p.natDegree := by
  classical
  by_contra hn
  have hlt := Nat.lt_of_not_ge hn
  have he : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    p (f := fun i : {i : m // p.eval (xs i) = 0} => xs i.val)
    (fun a b h => Subtype.ext (hinj h)) (fun i => i.property) hlt
  exact hp he

theorem evaluation_diagonal_rank {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℂ[X]) (hp : p ≠ 0) (xs : m → ℂ) (hinj : Function.Injective xs) :
    Fintype.card m - p.natDegree ≤ (Matrix.diagonal fun i : m => p.eval (xs i)).rank := by
  classical
  rw [Matrix.rank_diagonal]
  have h := nonzero_evaluation_count p hp xs hinj
  rw [Fintype.card_subtype_compl (fun i : m => p.eval (xs i) = 0)]
  omega

theorem rank_of_polynomial_submatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix n n ℂ) (e : m → n) (p : ℂ[X])
    (hp : p ≠ 0) (xs : m → ℂ) (hinj : Function.Injective xs)
    (hsub : A.submatrix e e = Matrix.diagonal fun i : m => p.eval (xs i)) :
    Fintype.card m - p.natDegree ≤ A.rank := by
  calc
    _ ≤ (Matrix.diagonal fun i : m => p.eval (xs i)).rank :=
      evaluation_diagonal_rank p hp xs hinj
    _ = (A.submatrix e e).rank := by rw [hsub]
    _ ≤ A.rank := Matrix.rank_submatrix_le A e e


end OneQubitObstruction

open Matrix BigOperators

namespace OneQubitObstruction

theorem projection_ranks_le {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (P : ι → Matrix m m ℂ) (hidem : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    ∑ i, (P i).rank ≤ Fintype.card m := by
  classical
  let V (i : ι) := LinearMap.range (P i).mulVecLin
  let sumMap : (∀ i, V i) →ₗ[ℂ] (m → ℂ) :=
    ∑ i, (V i).subtype.comp (LinearMap.proj i)
  have step (i j : ι) (v : V j) :
      (P i).mulVecLin (v : m → ℂ) = if i = j then (v : m → ℂ) else 0 := by
    obtain ⟨w, hw⟩ := v.property
    change (P j).mulVecLin w = (v : m → ℂ) at hw
    rw [← hw]
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
    split_ifs with h
    · subst j
      rw [hidem]
    · rw [horth i j h]
      simp
  have hinj : Function.Injective sumMap := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    funext i
    apply Subtype.ext
    have h := congrArg (P i).mulVecLin hv
    simp only [sumMap, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply, map_sum, map_zero] at h
    simpa [step] using h
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Module.finrank_pi] at h
  exact h

theorem large_projection_count {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (P : ι → Matrix m m ℂ) (hidem : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0)
    (s : Finset ι) (r : ℕ) (hr : ∀ i ∈ s, r ≤ (P i).rank) :
    s.card * r ≤ Fintype.card m := by
  classical
  calc
    s.card * r = ∑ i ∈ s, r := by simp
    _ ≤ ∑ i ∈ s, (P i).rank := Finset.sum_le_sum hr
    _ ≤ ∑ i, (P i).rank := Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.subset_univ s) (fun _ _ _ => Nat.zero_le _)
    _ ≤ Fintype.card m := projection_ranks_le P hidem horth


end OneQubitObstruction

open Matrix Polynomial BigOperators

namespace OneQubitObstruction

noncomputable def firstRow (m s : ℕ) (j : Fin s) (k : Fin (m+1)) : ℝ :=
  if k.val = j.val then if k.val = 0 then 1 else Real.sqrt (1/2) else 0

noncomputable def remainder (s : ℕ) (k : ℕ) : ℝ :=
  if k < s then 1/2 else 1

noncomputable def powerSum (s k : ℕ) : ℝ :=
  ∑ j : Fin s, ((k : ℝ)^j.val)^2

theorem powerSum_pos {s k : ℕ} (hs : 0 < s) : 0 < powerSum s k := by
  classical
  let j : Fin s := ⟨0, hs⟩
  have h := Finset.single_le_sum (f := fun i : Fin s => ((k : ℝ)^i.val)^2)
    (fun i hi => sq_nonneg _) (Finset.mem_univ j)
  have hj : ((k : ℝ)^j.val)^2 = 1 := by simp [j]
  rw [hj] at h
  unfold powerSum
  linarith

theorem remainder_pos (s k : ℕ) : 0 < remainder s k := by
  unfold remainder
  split_ifs <;> norm_num

noncomputable def lowerScale (s k : ℕ) : ℝ :=
  Real.sqrt (remainder s k / powerSum s k)

theorem lowerScale_pos {s k : ℕ} (hs : 0 < s) : 0 < lowerScale s k :=
  Real.sqrt_pos.2 (div_pos (remainder_pos s k) (powerSum_pos hs))

theorem lowerScale_sq {s k : ℕ} (hs : 0 < s) :
    lowerScale s k ^ 2 = remainder s k / powerSum s k :=
  Real.sq_sqrt (le_of_lt (div_pos (remainder_pos s k) (powerSum_pos hs)))

noncomputable def baseKraus (m s : ℕ) (j : Fin s) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  fun i k =>
    if i.val = 0 then (firstRow m s j k : ℂ)
    else if i = k then ((lowerScale s i.val * (i.val : ℝ)^j.val : ℝ) : ℂ) else 0

theorem firstRow_sum_sq {m s : ℕ} (k : Fin (m+1)) :
    (∑ j : Fin s, firstRow m s j k ^ 2) =
      if k.val < s then if k.val = 0 then 1 else 1/2 else 0 := by
  classical
  by_cases hk : k.val < s
  · let j : Fin s := ⟨k.val, hk⟩
    rw [ite_eq_left hk, Finset.sum_eq_single j]
    · unfold firstRow
      simp only [j, ↓reduceIte]
      split_ifs <;> norm_num [Real.sq_sqrt]
    · intro i hi hn
      have hne : k.val ≠ i.val := fun h => hn (Fin.ext h.symm)
      simp [firstRow, hne]
    · simp
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : k.val ≠ i.val := fun h => hk (h.symm ▸ i.isLt)
    simp [firstRow, hne]

theorem firstRow_mul_of_ne {m s : ℕ} (j : Fin s) (k l : Fin (m+1)) (h : k ≠ l) :
    firstRow m s j k * firstRow m s j l = 0 := by
  unfold firstRow
  by_cases hk : k.val = j.val
  · have hl : l.val ≠ j.val := fun e => h (Fin.ext (hk.trans e.symm))
    simp [hk, hl]
  · simp [hk]

theorem baseKraus_gram (m s : ℕ) (j : Fin s) (k l : Fin (m+1)) :
    ((baseKraus m s j)ᴴ * baseKraus m s j) k l =
      if k = l then
        ((firstRow m s j k ^ 2 +
          (if k.val = 0 then 0 else (lowerScale s k.val * (k.val : ℝ)^j.val)^2) : ℝ) : ℂ)
      else 0 := by
  classical
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl]
    simp only [Matrix.conjTranspose_apply, baseKraus, Fin.val_zero,
      ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Fin.val_succ, Nat.succ_ne_zero,
      Complex.ofReal_add, Complex.ofReal_pow]
    rw [pow_two]
    congr 1
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk]
      simp
      apply Finset.sum_eq_zero
      intro i hi
      have hn : i.succ ≠ k := by intro e; have := congrArg Fin.val e; simp [hk] at this
      simp [hn]
    · rw [ite_eq_right hk]
      let k' : Fin m := ⟨k.val - 1, by omega⟩
      have hks : k'.succ = k := Fin.ext (by simp [k']; omega)
      rw [Finset.sum_eq_single k']
      · have hv : k'.val + 1 = k.val := congrArg Fin.val hks
        simp [hks, hv, pow_two]
      · intro i hi hn
        have hne : i.succ ≠ k := by
          intro e
          apply hn
          exact Fin.succ_injective m (e.trans hks.symm)
        simp [hne]
      · simp
  · rw [ite_eq_right h]
    simp only [Matrix.conjTranspose_apply, baseKraus, Fin.val_zero,
      ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Fin.val_succ, Nat.succ_ne_zero]
    have hfirst : (firstRow m s j k : ℂ) * (firstRow m s j l : ℂ) = 0 := by
      exact_mod_cast firstRow_mul_of_ne j k l h
    rw [hfirst, zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hk : i.succ = k
    · have hl : i.succ ≠ l := fun e => h (hk.symm.trans e)
      simp [hk, h]
    · simp [hk]

theorem lower_sum_sq {s k : ℕ} (hs : 0 < s) :
    (∑ j : Fin s, (lowerScale s k * (k : ℝ)^j.val)^2) = remainder s k := by
  calc
    _ = ∑ j : Fin s, lowerScale s k ^ 2 * ((k : ℝ)^j.val)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = lowerScale s k ^ 2 * powerSum s k := by rw [powerSum, Finset.mul_sum]
    _ = remainder s k := by rw [lowerScale_sq hs, div_mul_cancel₀ _ (ne_of_gt (powerSum_pos hs))]

theorem baseKraus_normalized (m s : ℕ) (hs : 0 < s) :
    (∑ j : Fin s, (baseKraus m s j)ᴴ * baseKraus m s j) = 1 := by
  classical
  ext k l
  simp only [Matrix.sum_apply, baseKraus_gram, Matrix.one_apply]
  by_cases h : k = l
  · subst l
    simp only [↓reduceIte]
    rw [← Complex.ofReal_sum, Finset.sum_add_distrib, firstRow_sum_sq]
    by_cases hk : k.val = 0
    · simp [hk, ne_of_gt hs]
    · simp only [hk, ↓reduceIte, lower_sum_sq hs]
      unfold remainder
      split_ifs <;> norm_num
  · simp [h]

noncomputable def coefficientPoly {s : ℕ} (c : Fin s → ℂ) : ℂ[X] :=
  ∑ j, Polynomial.C (c j) * Polynomial.X ^ j.val

theorem coefficientPoly_coeff {s : ℕ} (c : Fin s → ℂ) (j : Fin s) :
    (coefficientPoly c).coeff j.val = c j := by
  classical
  unfold coefficientPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i hi hn
    have hne : i.val ≠ j.val := fun e => hn (Fin.ext e)
    simp [Ne.symm hne]
  · simp

theorem coefficientPoly_degree {s : ℕ} (c : Fin s → ℂ) :
    (coefficientPoly c).natDegree ≤ s-1 := by
  unfold coefficientPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem combination_submatrix (m s : ℕ) (c : Fin s → ℂ) :
    (∑ j, c j • baseKraus m s j : Matrix (Fin (m+1)) (Fin (m+1)) ℂ).submatrix
        Fin.succ Fin.succ =
      Matrix.diagonal (fun i : Fin m =>
        (lowerScale s i.succ.val : ℂ) * (coefficientPoly c).eval (i.succ.val : ℂ)) := by
  classical
  ext i k
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    baseKraus, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.succ_inj,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Matrix.diagonal_apply]
  by_cases h : i = k
  · subst k
    simp only [↓reduceIte, coefficientPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  · simp [h]

theorem combination_rank (m s : ℕ) (hs : 0 < s) (c : Fin s → ℂ)
    (hne : (∑ j, c j • baseKraus m s j : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) ≠ 0) :
    m+1-s ≤ (∑ j, c j • baseKraus m s j : Matrix (Fin (m+1)) (Fin (m+1)) ℂ).rank := by
  classical
  let p := coefficientPoly c
  have hp : p ≠ 0 := by
    intro he
    apply hne
    apply Finset.sum_eq_zero
    intro j hj
    have hc : c j = 0 := by
      rw [← coefficientPoly_coeff c j]
      change p.coeff j.val = 0
      rw [he]
      simp
    simp [hc]
  let xs (i : Fin m) : ℂ := i.succ.val
  have hi : Function.Injective xs := by
    intro a b hab
    have hab' : (a.succ.val : ℂ) = (b.succ.val : ℂ) := hab
    have h : a.succ.val = b.succ.val := by exact_mod_cast hab'
    exact Fin.succ_injective m (Fin.ext h)
  let D : Matrix (Fin m) (Fin m) ℂ :=
    diagonal (fun i => (lowerScale s i.succ.val : ℂ))
  let A : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => p.eval (xs i))
  have hD : D.det ≠ 0 := by
    dsimp [D]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact_mod_cast ne_of_gt (lowerScale_pos (s := s) (k := i.succ.val) hs)
  have hsub : (∑ j, c j • baseKraus m s j : Matrix (Fin (m+1)) (Fin (m+1)) ℂ).submatrix
       Fin.succ Fin.succ = D * A := by
    rw [combination_submatrix]
    simp [D, A, p, xs, Matrix.diagonal_mul_diagonal]
  have hdeg := coefficientPoly_degree c
  calc
    m+1-s ≤ m-p.natDegree := by dsimp [p]; omega
    _ ≤ A.rank := by simpa [A] using evaluation_diagonal_rank p hp xs hi
    _ = (D * A).rank := (Matrix.rank_mul_eq_right_of_det_ne_zero D A hD).symm
    _ ≤ (∑ j, c j • baseKraus m s j : Matrix (Fin (m+1)) (Fin (m+1)) ℂ).rank := by
      rw [← hsub]
      exact Matrix.rank_submatrix_le _ Fin.succ Fin.succ

theorem baseKraus_span_rank (m s : ℕ) (hs : 0 < s)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hA : A ∈ Submodule.span ℂ (Set.range (baseKraus m s))) (hne : A ≠ 0) :
    m+1-s ≤ A.rank := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  rw [← hc] at hne ⊢
  exact combination_rank m s hs c hne

theorem baseKraus_output_weight (m s : ℕ) (hsd : s ≤ m+1) :
    (s : ℝ)/2 ≤ (∑ j : Fin s, ((baseKraus m s j * (baseKraus m s j)ᴴ) 0 0).re) := by
  classical
  have hrow (j : Fin s) :
      ((baseKraus m s j * (baseKraus m s j)ᴴ) 0 0).re ≥ 1/2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, baseKraus, Fin.val_zero, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re]
    let k : Fin (m+1) := ⟨j.val, lt_of_lt_of_le j.isLt hsd⟩
    have h := Finset.single_le_sum (f := fun i : Fin (m+1) =>
      firstRow m s j i * firstRow m s j i) (fun i hi => mul_self_nonneg _) (Finset.mem_univ k)
    apply le_trans ?_ h
    unfold firstRow
    simp only [k, ↓reduceIte]
    split_ifs <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]
  calc
    (s:ℝ)/2 = ∑ j : Fin s, (1/2:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum (fun j hj => hrow j)


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace OneQubitObstruction

noncomputable def krausLinear {d s : ℕ} (K : Fin s → Matrix (Fin d) (Fin d) ℂ) :
    CStarMatrix (Fin d) (Fin d) ℂ →ₗ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ :=
  ∑ j, LinearMap.mulLeftRight ℂ
    (CStarMatrix.ofMatrix (K j), star (CStarMatrix.ofMatrix (K j)))

theorem krausLinear_apply {d s : ℕ} (K : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (X : CStarMatrix (Fin d) (Fin d) ℂ) :
    krausLinear K X = ∑ j, CStarMatrix.ofMatrix (K j) * X *
      star (CStarMatrix.ofMatrix (K j)) := by
  simp [krausLinear, LinearMap.mulLeftRight_apply]

noncomputable def blockDiag {d k : ℕ} (K : CStarMatrix (Fin d) (Fin d) ℂ) :
    CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin d) (Fin d) ℂ) :=
  CStarMatrix.ofMatrix (Matrix.diagonal (fun _ => K))

theorem blockDiag_conjugate {d k : ℕ} (K : CStarMatrix (Fin d) (Fin d) ℂ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin d) (Fin d) ℂ)) :
    blockDiag K * M * star (blockDiag K) = M.map (fun X => K * X * star K) := by
  classical
  change Matrix.diagonal (fun _ : Fin k => K) * (CStarMatrix.ofMatrix.symm M) *
      (Matrix.diagonal (fun _ : Fin k => K))ᴴ = _
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, CStarMatrix.map_apply]

noncomputable def krausCP {d s : ℕ} (K : Fin s → Matrix (Fin d) (Fin d) ℂ) :
    CompletelyPositiveMap (CStarMatrix (Fin d) (Fin d) ℂ) (CStarMatrix (Fin d) (Fin d) ℂ) where
  toLinearMap := krausLinear K
  map_cstarMatrix_nonneg' := by
    intro k M hM
    have hmap : M.map (krausLinear K) =
        ∑ j, blockDiag (CStarMatrix.ofMatrix (K j)) * M *
          star (blockDiag (CStarMatrix.ofMatrix (K j))) := by
      apply CStarMatrix.ext
      intro a b
      rw [CStarMatrix.map_apply, krausLinear_apply]
      change _ = (∑ j, CStarMatrix.ofMatrix.symm
        (blockDiag (CStarMatrix.ofMatrix (K j)) * M *
          star (blockDiag (CStarMatrix.ofMatrix (K j))))) a b
      rw [Matrix.sum_apply]
      simp only [blockDiag_conjugate, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.map_apply]
    rw [hmap]
    exact Finset.sum_nonneg fun j _ => star_right_conjugate_nonneg hM _

theorem krausCP_apply {d s : ℕ} (K : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    CStarMatrix.ofMatrix.symm (krausCP K (CStarMatrix.ofMatrix X)) =
      ∑ j, K j * X * (K j)ᴴ := by
  change krausLinear K (CStarMatrix.ofMatrix X) = _
  rw [krausLinear_apply]
  rfl

noncomputable def channelOfKraus {d s : ℕ} (K : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) : OneQubitSimulation.Channel d where
  toCompletelyPositiveMap := krausCP K
  trace_preserving := by
    intro X
    change Matrix.trace (CStarMatrix.ofMatrix.symm (krausCP K X)) = Matrix.trace X
    have hcp := krausCP_apply K (CStarMatrix.ofMatrix.symm X)
    rw [CStarMatrix.ofMatrix.apply_symm_apply] at hcp
    rw [hcp, Matrix.trace_sum]
    have hmove : ∀ j, Matrix.trace (K j * CStarMatrix.ofMatrix.symm X * (K j)ᴴ) =
        Matrix.trace (((K j)ᴴ * K j) * CStarMatrix.ofMatrix.symm X) := by
      intro j
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [hmove]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul]
    rfl


end OneQubitObstruction

open Matrix BigOperators
open scoped ComplexOrder

namespace OneQubitObstruction

noncomputable def weightedGram {ι m : Type*} [Fintype ι]
    (A : ι → m → ℂ) (w : ι → ℝ) : Matrix m m ℂ :=
  fun a b => ∑ i, (w i : ℂ) * A i a * star (A i b)

noncomputable def weightedColumns {ι m : Type*}
    (A : ι → m → ℂ) (w : ι → ℝ) : Matrix m ι ℂ :=
  fun a i => (Real.sqrt (w i) : ℂ) * A i a

theorem weightedGram_factor {ι m : Type*} [Fintype ι]
    (A : ι → m → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    weightedGram A w = weightedColumns A w * (weightedColumns A w)ᴴ := by
  ext a b
  rw [Matrix.mul_apply]
  unfold weightedGram weightedColumns
  apply Finset.sum_congr rfl
  intro i hi
  change (w i : ℂ) * A i a * star (A i b) =
    ((Real.sqrt (w i):ℂ) * A i a) * star ((Real.sqrt (w i):ℂ) * A i b)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hs : (Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ) = w i := by
    exact_mod_cast Real.mul_self_sqrt (hw i)
  calc
    _ = ((Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ)) * A i a *
          (starRingEnd ℂ) (A i b) := by rw [hs]
    _ = _ := by ring

theorem range_gram_eq {ι m : Type*} [Fintype ι] [Fintype m]
    (V : Matrix m ι ℂ) :
    LinearMap.range (V * Vᴴ).mulVecLin = LinearMap.range V.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact Matrix.rank_self_mul_conjTranspose V

theorem weighted_gram_support {ι κ m : Type*}
    [Fintype ι] [Fintype κ] [Fintype m]
    (A : ι → m → ℂ) (K : κ → m → ℂ) (w : ι → ℝ) (v : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (heq : weightedGram A w = weightedGram K v)
    (i : ι) (hi : 0 < w i) :
    A i ∈ Submodule.span ℂ (Set.range K) := by
  have hspan : Submodule.span ℂ (Set.range (weightedColumns A w).col) =
      Submodule.span ℂ (Set.range (weightedColumns K v).col) := by
    rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, ← range_gram_eq,
      ← range_gram_eq (weightedColumns K v), ← weightedGram_factor _ _ hw,
      ← weightedGram_factor _ _ hv, heq]
  have hle : Submodule.span ℂ (Set.range (weightedColumns K v).col) ≤
      Submodule.span ℂ (Set.range K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (Real.sqrt (v j) : ℂ) • K j ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : (Real.sqrt (w i) : ℂ) • A i ∈ Submodule.span ℂ (Set.range K) := by
    apply hle
    rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hz : (Real.sqrt (w i) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 hi)
  have h := Submodule.smul_mem (Submodule.span ℂ (Set.range K))
    (Real.sqrt (w i) : ℂ)⁻¹ hmem
  rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at h
  exact h


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation

namespace OneQubitObstruction

@[reducible] def Leaves {d : ℕ} : {R : ℕ} → Protocol d R → Type
  | _, .leaf _ => Unit
  | _, .node _ _ _ child => Σ o, Leaves (child o)

@[instance_reducible] noncomputable def leavesFintype {d : ℕ} : {R : ℕ} → (p : Protocol d R) → Fintype (Leaves p)
  | _, .leaf _ => inferInstanceAs (Fintype Unit)
  | _, .node _ _ _ child => by
    change Fintype (Σ o, Leaves (child o))
    letI : ∀ o, Fintype (Leaves (child o)) := fun o => leavesFintype (child o)
    infer_instance

noncomputable instance {d R : ℕ} (p : Protocol d R) : Fintype (Leaves p) := leavesFintype p

noncomputable def leafKraus {d : ℕ} :
    {R : ℕ} → (p : Protocol d R) → Workspace d → Leaves p → Fin 2 → SystemMatrix d
  | _, .leaf s, B, _, a => if s then Protocol.kraus B a else 0
  | _, .node _ U P child, B, l, a =>
      leafKraus (child l.1) (P.projector l.1 * (U : Workspace d) * B) l.2 a

theorem map_eq_leaf_sum {d R : ℕ} (p : Protocol d R) (B : Workspace d) (X : SystemMatrix d) :
    p.successfulMapFrom B X = ∑ l : Leaves p, ∑ a : Fin 2,
      leafKraus p B l a * X * (leafKraus p B l a)ᴴ := by
  induction p generalizing B with
  | leaf s =>
    cases s <;> simp [Protocol.successfulMapFrom, leafKraus, Leaves]
  | node k U P child ih =>
    change (∑ o, (child o).successfulMapFrom (P.projector o * (U : Workspace d) * B) X) =
      ∑ l : (Σ o, Leaves (child o)), ∑ a : Fin 2,
        leafKraus (child l.1) (P.projector l.1 * (U : Workspace d) * B) l.2 a * X *
          (leafKraus (child l.1) (P.projector l.1 * (U : Workspace d) * B) l.2 a)ᴴ
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro o ho
    exact ih o _

theorem leaf_rank_le {d R : ℕ} (p : Protocol d R) (B : Workspace d)
    (l : Leaves p) (a : Fin 2) :
    (leafKraus p B l a).rank ≤ (CStarMatrix.ofMatrix.symm B).rank := by
  induction p generalizing B with
  | leaf s =>
    cases s
    · simp [leafKraus]
    · simp only [leafKraus, ↓reduceIte, Protocol.kraus]
      exact Matrix.rank_submatrix_le _ _ _
  | node k U P child ih =>
    change (leafKraus (child l.1) (P.projector l.1 * (U : Workspace d) * B) l.2 a).rank ≤ _
    calc
      _ ≤ (CStarMatrix.ofMatrix.symm (P.projector l.1 * (U : Workspace d) * B)).rank :=
        ih l.1 _ l.2
      _ ≤ (CStarMatrix.ofMatrix.symm B).rank := Matrix.rank_mul_le_right _ _

theorem child_rank_le_projection {d : ℕ} {R : ℕ} {k : ℕ}
    (U : unitary (Workspace d)) (P : Measurement d k)
    (child : Fin k → Protocol d R) (B : Workspace d) (o : Fin k)
    (l : Leaves (child o)) (a : Fin 2) :
    (leafKraus (child o) (P.projector o * (U : Workspace d) * B) l a).rank ≤
      (CStarMatrix.ofMatrix.symm (P.projector o)).rank := by
  calc
    _ ≤ (CStarMatrix.ofMatrix.symm (P.projector o * (U : Workspace d) * B)).rank :=
      leaf_rank_le _ _ _ _
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation

namespace OneQubitObstruction

noncomputable def rowWeight {n m : Type*} [Fintype m] (A : Matrix n m ℂ) (i : n) : ℝ :=
  (A * Aᴴ) i i |>.re

theorem rowWeight_eq_sum {n m : Type*} [Fintype m] (A : Matrix n m ℂ) (i : n) :
    rowWeight A i = ∑ j, Complex.normSq (A i j) := by
  unfold rowWeight
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem rowWeight_nonneg {n m : Type*} [Fintype m] (A : Matrix n m ℂ) (i : n) :
    0 ≤ rowWeight A i := by
  rw [rowWeight_eq_sum]
  exact Finset.sum_nonneg fun j hj => Complex.normSq_nonneg _

theorem rowWeight_zero {n m : Type*} [Fintype m] (i : n) :
    rowWeight (0 : Matrix n m ℂ) i = 0 := by simp [rowWeight]

theorem rowWeight_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A * Aᴴ ≤ 1) (i : n) :
    rowWeight A i ≤ 1 := by
  have h := (Matrix.le_iff.mp hA).diag_nonneg (i := i)
  have hr := (Complex.le_def.mp h).1
  simpa [rowWeight, Matrix.sub_apply, Matrix.one_apply] using hr

theorem projection_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hs : Pᴴ = P) (hi : P * P = P) :
    P ≤ 1 := by
  have h := mul_star_self_nonneg (1-P)
  have hstar : star (1-P : Matrix n n ℂ) = 1-P := by
    change (1-P)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hs]
  rw [hstar, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hi] at h
  have he : (1:Matrix n n ℂ) - P - (P-P) = 1-P := by simp
  rw [one_mul, he] at h
  exact sub_nonneg.mp h

theorem multiply_contraction {n : Type*} [Fintype n] [DecidableEq n]
    (P U B : Matrix n n ℂ) (hs : Pᴴ = P) (hi : P * P = P)
    (hu : U * Uᴴ = 1) (hb : B * Bᴴ ≤ 1) :
    (P*U*B) * (P*U*B)ᴴ ≤ 1 := by
  calc
    _ = (P*U) * (B * Bᴴ) * (P*U)ᴴ := by
      simp only [Matrix.conjTranspose_mul]
      noncomm_ring
    _ ≤ (P*U) * 1 * (P*U)ᴴ := by
      exact star_right_conjugate_le_conjugate hb (P*U)
    _ = P := by
      simp only [mul_one, Matrix.conjTranspose_mul, hs, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hu, one_mul, hi]
    _ ≤ 1 := projection_le_one P hs hi

theorem branch_contraction {d k : ℕ} (P : Measurement d k) (U : unitary (Workspace d))
    (B : Workspace d) (o : Fin k)
    (hB : CStarMatrix.ofMatrix.symm B * (CStarMatrix.ofMatrix.symm B)ᴴ ≤ 1) :
    let C := CStarMatrix.ofMatrix.symm (P.projector o * (U : Workspace d) * B)
    C * Cᴴ ≤ 1 := by
  let V := CStarMatrix.ofMatrix.symm (P.projector o)
  let W := CStarMatrix.ofMatrix.symm (U : Workspace d)
  have hu : W * Wᴴ = 1 := by
    exact Unitary.coe_mul_star_self U
  have hs : Vᴴ = V := P.selfAdjoint o
  have hi : V * V = V := P.idempotent o
  exact multiply_contraction V W (CStarMatrix.ofMatrix.symm B) hs hi hu hB

theorem compression_rowWeight {d : ℕ} (B : Workspace d) (a : Fin 2) (i : Fin d)
    (hB : CStarMatrix.ofMatrix.symm B * (CStarMatrix.ofMatrix.symm B)ᴴ ≤ 1) :
    rowWeight (Protocol.kraus B a) i ≤ 1 := by
  calc
    _ = ∑ j : Fin d, Complex.normSq ((CStarMatrix.ofMatrix.symm B) (i,a) (j,0)) := by
      rw [rowWeight_eq_sum]
      rfl
    _ ≤ ∑ j : Fin d, ∑ b : Fin 2,
          Complex.normSq ((CStarMatrix.ofMatrix.symm B) (i,a) (j,b)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.single_le_sum
        (f := fun b : Fin 2 => Complex.normSq (CStarMatrix.ofMatrix.symm B (i,a) (j,b)))
        (fun b hb => Complex.normSq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    _ = rowWeight (CStarMatrix.ofMatrix.symm B) (i,a) := by
      rw [rowWeight_eq_sum, Fintype.sum_prod_type]
    _ ≤ 1 := rowWeight_le_one _ hB _


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation

namespace OneQubitObstruction

def leafRankAtLeast {d R : ℕ} (p : Protocol d R) (B : Workspace d) (r : ℕ) : Prop :=
  ∀ l : Leaves p, ∀ a : Fin 2, leafKraus p B l a ≠ 0 → r ≤ (leafKraus p B l a).rank

theorem zero_leaves_map {d R : ℕ} (p : Protocol d R) (B : Workspace d)
    (h : ∀ l : Leaves p, ∀ a : Fin 2, leafKraus p B l a = 0) (X : SystemMatrix d) :
    p.successfulMapFrom B X = 0 := by
  rw [map_eq_leaf_sum]
  simp [h]

theorem protocol_tree_bound {d R r : ℕ} (hr : 0 < r) (hd : d * 2 ≤ 4*r)
    (p : Protocol d R) (B : Workspace d) (i : Fin d)
    (hB : CStarMatrix.ofMatrix.symm B * (CStarMatrix.ofMatrix.symm B)ᴴ ≤ 1)
    (hRank : leafRankAtLeast p B r) :
    ((p.successfulMapFrom B (1 : SystemMatrix d)) i i).re ≤ 2 * (4:ℝ)^R := by
  classical
  induction p generalizing B with
  | leaf s =>
    rename_i depth
    cases s
    · simp [Protocol.successfulMapFrom]
    · simp only [Protocol.successfulMapFrom, Matrix.mul_one, Matrix.sum_apply, Complex.re_sum]
      calc
        _ ≤ ∑ a : Fin 2, (1:ℝ) := Finset.sum_le_sum (fun a ha =>
          compression_rowWeight B a i hB)
        _ = 2 := by simp
        _ ≤ _ := by
          have h : (1:ℝ) ≤ (4:ℝ)^depth := one_le_pow₀ (by norm_num)
          linarith
  | node k U P child ih =>
    rename_i depth
    let C (o : Fin k) := P.projector o * (U : Workspace d) * B
    let s : Finset (Fin k) := Finset.univ.filter
      (fun o => ∃ l : Leaves (child o), ∃ a : Fin 2, leafKraus (child o) (C o) l a ≠ 0)
    have hs (o : Fin k) (ho : o ∈ s) :
        r ≤ (CStarMatrix.ofMatrix.symm (P.projector o)).rank := by
      have hex : ∃ l : Leaves (child o), ∃ a : Fin 2,
          leafKraus (child o) (C o) l a ≠ 0 := (Finset.mem_filter.mp ho).2
      obtain ⟨l,a,hne⟩ := hex
      have hrank : r ≤ (leafKraus (child o) (C o) l a).rank := hRank ⟨o,l⟩ a hne
      exact hrank.trans (child_rank_le_projection U P child B o l a)
    have hcard : s.card ≤ 4 := by
      have h := large_projection_count
        (fun o => CStarMatrix.ofMatrix.symm (P.projector o))
        P.idempotent P.orthogonal s r hs
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      exact Nat.le_of_mul_le_mul_right (h.trans hd) hr
    have hchild (o : Fin k) : leafRankAtLeast (child o) (C o) r := by
      intro l a hne
      exact hRank ⟨o,l⟩ a hne
    have hzero (o : Fin k) (ho : o ∉ s) :
        (child o).successfulMapFrom (C o) (1 : SystemMatrix d) = 0 := by
      apply zero_leaves_map
      intro l a
      by_contra hne
      apply ho
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l,a,hne⟩
    simp only [Protocol.successfulMapFrom, Matrix.sum_apply, Complex.re_sum]
    change (∑ o, ((child o).successfulMapFrom (C o) (1 : SystemMatrix d) i i).re) ≤ _
    have hsum : (∑ o, ((child o).successfulMapFrom (C o) (1 : SystemMatrix d) i i).re) =
        ∑ o ∈ s, ((child o).successfulMapFrom (C o) (1 : SystemMatrix d) i i).re := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro o ho hnot
      simp [hzero o hnot]
    rw [hsum]
    calc
      _ ≤ ∑ o ∈ s, (2 * (4:ℝ)^depth) :=
        Finset.sum_le_sum (fun o ho => ih o (C o) (branch_contraction P U B o hB) (hchild o))
      _ = (s.card : ℝ) * (2 * (4:ℝ)^depth) := by simp
      _ ≤ 4 * (2 * (4:ℝ)^depth) := by
        gcongr
        exact_mod_cast hcard
      _ = 2 * (4:ℝ)^(depth+1) := by rw [pow_succ]; ring


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation

namespace OneQubitObstruction

theorem matrix_unit_action {d : ℕ} (A : SystemMatrix d) (i j k l : Fin d) :
    (A * Matrix.single k l (1:ℂ) * Aᴴ) i j = A i k * star (A j l) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · simp
  · intro b hb hne
    rw [Matrix.mul_single_apply_of_ne (c := (1:ℂ)) k l i b hne A]
    simp
  · simp

abbrev JointIndex {d R : ℕ} (p : RandomizedProtocol d R) :=
  Σ t : Fin p.seeds, Leaves (p.tree t) × Fin 2

noncomputable def jointKraus {d R : ℕ} (p : RandomizedProtocol d R) (u : JointIndex p) :
    SystemMatrix d :=
  leafKraus (p.tree u.1) 1 u.2.1 u.2.2

noncomputable def jointWeight {d R : ℕ} (p : RandomizedProtocol d R) (u : JointIndex p) : ℝ :=
  p.probability.weights u.1

def vectorize {d : ℕ} (A : SystemMatrix d) (u : Fin d × Fin d) : ℂ := A u.1 u.2

theorem mixture_equal_gram {d R s : ℕ} (p : RandomizedProtocol d R)
    (K : Fin s → SystemMatrix d) (q : ℝ)
    (h : ∀ X : SystemMatrix d, p.mixtureMap X = (q:ℂ) • ∑ j, K j * X * (K j)ᴴ) :
    weightedGram (fun u : JointIndex p => vectorize (jointKraus p u)) (jointWeight p) =
    weightedGram (fun j => vectorize (K j)) (fun _ => q) := by
  classical
  ext a b
  have hh := congrArg (fun M : SystemMatrix d => M a.1 b.1)
    (h (Matrix.single a.2 b.2 1))
  simp only [RandomizedProtocol.mixtureMap] at hh
  simp_rw [map_eq_leaf_sum] at hh
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrix_unit_action] at hh
  unfold weightedGram
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, jointWeight, jointKraus, vectorize]
  simp_rw [Finset.mul_sum] at hh
  simpa only [mul_assoc] using hh

theorem positive_seed_support {d R s : ℕ} (p : RandomizedProtocol d R)
    (K : Fin s → SystemMatrix d) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ X : SystemMatrix d, p.mixtureMap X = (q:ℂ) • ∑ j, K j * X * (K j)ᴴ)
    (t : Fin p.seeds) (ht : 0 < p.probability.weights t)
    (l : Leaves (p.tree t)) (a : Fin 2) :
    leafKraus (p.tree t) 1 l a ∈ Submodule.span ℂ (Set.range K) := by
  have hv := weighted_gram_support
    (fun u : JointIndex p => vectorize (jointKraus p u))
    (fun j => vectorize (K j)) (jointWeight p) (fun _ => q)
    (fun u => p.probability.weights_nonneg u.1) (fun _ => hq)
    (mixture_equal_gram p K q h) ⟨t,l,a⟩ ht
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨c, ?_⟩
  ext i j
  have hh := congrFun hc (i,j)
  rw [Matrix.sum_apply]
  simpa [vectorize, jointKraus] using hh


end OneQubitObstruction

open Matrix BigOperators
open scoped CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation

namespace OneQubitObstruction

theorem mixture_tree_bound {d R s r : ℕ} (hr : 0 < r) (hd : d*2 ≤ 4*r)
    (p : RandomizedProtocol d R) (K : Fin s → SystemMatrix d)
    (hK : ∀ A ∈ Submodule.span ℂ (Set.range K), A ≠ 0 → r ≤ A.rank)
    (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ X : SystemMatrix d, p.mixtureMap X = (q:ℂ) • ∑ j, K j * X * (K j)ᴴ)
    (i : Fin d) :
    (p.mixtureMap 1 i i).re ≤ 2*(4:ℝ)^R := by
  have hseed (t : Fin p.seeds) :
      p.probability.weights t * ((p.tree t).successfulMapFrom 1 1 i i).re ≤
        p.probability.weights t * (2*(4:ℝ)^R) := by
    have hn := p.probability.weights_nonneg t
    by_cases ht : 0 < p.probability.weights t
    · apply mul_le_mul_of_nonneg_left _ hn
      apply protocol_tree_bound hr hd (p.tree t) 1 i
      · change (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) * (1:Matrix _ _ ℂ)ᴴ ≤ 1
        simp
      · intro l a hne
        exact hK _ (positive_seed_support p K q hq h t ht l a) hne
    · have hz : p.probability.weights t = 0 := le_antisymm (le_of_not_gt ht) hn
      simp [hz]
  unfold RandomizedProtocol.mixtureMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ ∑ t : Fin p.seeds, p.probability.weights t * (2*(4:ℝ)^R) :=
      Finset.sum_le_sum fun t ht => hseed t
    _ = _ := by rw [← Finset.sum_mul, p.probability.total_of_fintype, one_mul]

theorem impossibility_quantitative {R m s : ℕ} (hs : 0 < s)
    (hsd : s ≤ m+1) (hd : m+1 = 2*s)
    (p : RandomizedProtocol (m+1) R) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ X : SystemMatrix (m+1), p.mixtureMap X =
      (q:ℂ) • ∑ j, baseKraus m s j * X * (baseKraus m s j)ᴴ) :
    q*(s:ℝ)/2 ≤ 2*(4:ℝ)^R := by
  have hspan : ∀ A ∈ Submodule.span ℂ (Set.range (baseKraus m s)), A ≠ 0 → s ≤ A.rank := by
    intro A hA hne
    have hh := baseKraus_span_rank m s hs A hA hne
    omega
  have hbound := mixture_tree_bound hs (by omega) p (baseKraus m s) hspan q hq h 0
  have hweight := baseKraus_output_weight m s hsd
  have hI := h 1
  rw [hI] at hbound
  simp only [Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.sum_apply, Complex.re_sum] at hbound
  have hle := mul_le_mul_of_nonneg_left hweight hq
  linarith

end OneQubitObstruction

open OneQubitObstruction

theorem OneQubitObstruction.disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨R,q0,hq0,h⟩ := h
  obtain ⟨s,hsbig⟩ := exists_nat_gt (4*(4:ℝ)^R/q0)
  have hsr : 0 < (s:ℝ) := lt_trans (by positivity) hsbig
  have hs : 0 < s := by exact_mod_cast hsr
  let m := 2*s-1
  have hd : m+1 = 2*s := by dsimp [m]; omega
  have hsd : s ≤ m+1 := by omega
  let K := baseKraus m s
  let phi : Channel (m+1) := channelOfKraus K (baseKraus_normalized m s hs)
  obtain ⟨p,q,hq,hmap⟩ := h (m+1) phi
  have hq' : 0 ≤ q := le_trans (le_of_lt hq0) hq
  have hmap' : ∀ X : SystemMatrix (m+1), p.mixtureMap X =
          (q:ℂ) • ∑ j, baseKraus m s j * X * (baseKraus m s j)ᴴ := by
    intro X
    rw [hmap X]
    change (q:ℂ) • CStarMatrix.ofMatrix.symm (krausCP K (CStarMatrix.ofMatrix X)) = _
    rw [krausCP_apply]
  have hb := impossibility_quantitative hs hsd hd p q hq' hmap'
  have hlarge : 4*(4:ℝ)^R < (s:ℝ)*q0 := (div_lt_iff₀ hq0).mp hsbig
  have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hsr)
  nlinarith
