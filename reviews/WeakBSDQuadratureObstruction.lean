import Mathlib
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

/-! Refutation of the exact global factorization hypothesis in the weak BSD quadrature reduction. -/

open scoped Topology

namespace WeakBSDCompletionFactor

/-- A Mellin comparison in the convergence half-plane determines the entire
L-function by multiplication by reciprocal Gamma. -/
theorem uncompleted_eq {L Λ : ℂ → ℂ} {c : ℂ}
    (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hmatch : ∀ s : ℂ, 3 < s.re → Λ s = Complex.exp (-(c * s)) * Complex.Gamma s * L s)
    : L = fun s => Complex.exp (c * s) * (Complex.Gamma s)⁻¹ * Λ s := by
  let F : ℂ → ℂ := fun s => Complex.exp (c * s) * (Complex.Gamma s)⁻¹ * Λ s
  have hExp : Differentiable ℂ (fun s : ℂ => Complex.exp (c * s)) := by fun_prop
  have hF : Differentiable ℂ F := (hExp.mul Complex.differentiable_one_div_Gamma).mul hΛ
  have hagree (s : ℂ) (hs : 3 < s.re) : F s = L s := by
    have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    dsimp only [F]
    rw [hmatch s hs, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero, hGamma]
  have hev : F =ᶠ[𝓝 (4 : ℂ)] L := by
    filter_upwards [(Complex.isOpen_re_gt 3).mem_nhds (by norm_num : (3 : ℝ) < (4 : ℂ).re)]
      with s hs
    exact hagree s hs
  have hFan : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  exact (hFan.eq_of_eventuallyEq (fun z _ => hL.analyticAt z) hev).symm

/-- The ordinary completion factor gives an identity on a neighborhood of the central point. -/
theorem local_completion_factorization {L Λ : ℂ → ℂ} {c : ℂ}
    (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hmatch : ∀ s : ℂ, 3 < s.re → Λ s = Complex.exp (-(c * s)) * Complex.Gamma s * L s) :
    Λ =ᶠ[𝓝 (1 : ℂ)] fun s => Complex.exp (-(c * s)) * Complex.Gamma s * L s := by
  have heq := uncompleted_eq hL hΛ hmatch
  filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
    with s hs
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  rw [congrFun heq s, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero, hGamma]

/-- A completed function and its uncompleted entire L-function cannot satisfy a
global pointwise factorization if reflection sends a nonzero value to a Gamma pole. -/
theorem no_global_factorization {L Λ G : ℂ → ℂ} {c ε : ℂ}
    (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ) (hε : ε ≠ 0)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s)
    (hmatch : ∀ s : ℂ, 3 < s.re → Λ s = Complex.exp (-(c * s)) * Complex.Gamma s * L s)
    {n : ℕ} (hn : 3 < ((n : ℂ) + 2).re) (hvalue : L ((n : ℂ) + 2) ≠ 0)
    (hprod : Λ = G * L) : False := by
  have heq := uncompleted_eq hL hΛ hmatch
  have hneg : L (-(n : ℂ)) = 0 := by
    simp [congrFun heq (-(n : ℂ)), Complex.Gamma_neg_nat_eq_zero]
  have hpos : Λ ((n : ℂ) + 2) ≠ 0 := by
    rw [hmatch _ hn]
    exact mul_ne_zero
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (by linarith))) hvalue
  have hΛneg : Λ (-(n : ℂ)) = 0 := by rw [hprod, Pi.mul_apply, hneg, mul_zero]
  apply mul_ne_zero hε hpos
  have hr := hreflect ((n : ℂ) + 2)
  rw [show (2 : ℂ) - ((n : ℂ) + 2) = -(n : ℂ) by ring, hΛneg] at hr
  exact hr.symm

end WeakBSDCompletionFactor

open Filter Set WeierstrassCurve
open scoped Topology

namespace WeakBSDCompletionFactor

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

/-- The real and imaginary identities in the reduction determine the full complex Fourier sum. -/
private theorem hasSum_fourier (E : Affine ℚ) {P : WeakFEPair ℂ} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hIm : (P.f t).im = 0)
    (hRe : (P.f t).re = ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) *
      Real.exp (-(α * ((n : ℝ) + 1)) * t)) :
    HasSum (fun n : ℕ => (E.LFunction n : ℂ) *
      (Real.exp (-(α * (n : ℝ)) * t) : ℂ)) (P.f t) := by
  let b (n : ℕ) : ℝ := (E.LFunction n : ℝ) * Real.exp (-(α * (n : ℝ)) * t)
  have hb : Summable b := by
    refine Summable.of_norm_bounded (Real.summable_pow_mul_exp_neg_nat_mul 2 (mul_pos hα ht)) ?_
    intro n
    change ‖(E.LFunction n : ℝ) * Real.exp (-(α * (n : ℝ)) * t)‖ ≤
      (n : ℝ) ^ 2 * Real.exp (-(α * t) * (n : ℝ))
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp,
      show -(α * (n : ℝ)) * t = -(α * t) * (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (elliptic_coefficient_bound E n) (Real.exp_pos _).le
  have hb0 : b 0 = 0 := by simp [b]
  have hre : (P.f t).re = ∑' n, b n := by
    rw [hb.tsum_eq_zero_add, hb0, zero_add]
    simpa only [b, Nat.cast_succ] using hRe
  have hcast : ((∑' n, b n : ℝ) : ℂ) = P.f t := by
    apply Complex.ext
    · simpa using hre.symm
    · simpa using hIm.symm
  rw [← hcast]
  simpa only [b, Complex.ofReal_mul, Complex.ofReal_intCast] using
    Complex.hasSum_ofReal.mpr hb.hasSum

/-- Absolute convergence of the elliptic Dirichlet series justifies the Mellin comparison. -/
private theorem completed_eq_dirichlet (E : Affine ℚ) {P : WeakFEPair ℂ} {α : ℝ}
    (hα : 0 < α) (hP : IsStrongFEPair P)
    (hIm : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hRe : ∀ t : ℝ, 0 < t → (P.f t).re = ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) *
      Real.exp (-(α * ((n : ℝ) + 1)) * t))
    {s : ℂ} (hs : 3 < s.re) :
    P.Λ s = (α : ℂ) ^ (-s) * Complex.Gamma s * E.LSeries s := by
  let a (n : ℕ) : ℂ := (E.LFunction n : ℂ)
  let q (n : ℕ) : ℝ := α * (n : ℝ)
  have hsum : LSeriesSummable a s :=
    (elliptic_summable_three E).of_re_le_re (by simpa using hs.le)
  have hscaled : Summable fun n => ‖a n‖ / (q n) ^ s.re := by
    refine (hsum.norm.mul_left ((α ^ s.re)⁻¹)).congr (fun n => ?_)
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    rw [if_neg hn, show q n = α * (n : ℝ) by rfl,
      Real.mul_rpow hα.le (Nat.cast_nonneg n)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hq (n : ℕ) : a n = 0 ∨ 0 < q n := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl (by simp [a])
    · exact Or.inr (mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hm := hasSum_mellin hq (by linarith : 0 < s.re)
    (fun t ht => hasSum_fourier E hα ht (hIm t ht) (hRe t ht)) hscaled
  rw [hP.Λ_eq, ← hm.tsum_eq]
  change _ = _ * _ * LSeries a s
  rw [LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [a]
  · have hpow : (q n : ℂ) ^ s = (α : ℂ) ^ s * (n : ℂ) ^ s := by
      simpa only [q, Complex.ofReal_mul, Complex.ofReal_natCast] using
        (Complex.mul_cpow_ofReal_nonneg hα.le (Nat.cast_nonneg n) s)
    rw [hpow, LSeries.term_of_ne_zero hn, Complex.cpow_neg]
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- No witnesses with the listed Fourier series can satisfy the global product identity. -/
theorem exact_completion_obstruction (E : Affine ℚ) {P : WeakFEPair ℂ}
    {α : ℝ} {L G : ℂ → ℂ} (hα : 0 < α) (hL : HasseWeil.HasAnalyticContinuation E L)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hprod : P.Λ = G * L)
    (hIm : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hRe : ∀ t : ℝ, 0 < t → (P.f t).re = ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) *
      Real.exp (-(α * ((n : ℝ) + 1)) * t)) : False := by
  let a (n : ℕ) : ℂ := (E.LFunction n : ℂ)
  have hone : a 1 = 1 := by
    simp [a, OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.LFunction_one E]
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    (elliptic_summable_three E).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hlim : Tendsto (fun x : ℝ => LSeries a x) atTop (𝓝 1) := by
    simpa only [hone] using LSeries.tendsto_atTop habs
  have hne := (hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ne one_ne_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hne
  let n := N + 2
  have hn : 3 < ((n : ℂ) + 2).re := by
    norm_num [n, Complex.add_re]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hvalue : L ((n : ℂ) + 2) ≠ 0 := by
    rw [hL.2 _ (by linarith : 3 / 2 < ((n : ℂ) + 2).re)]
    change LSeries a ((n : ℂ) + 2) ≠ 0
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] using
      hN (n + 2) (by dsimp [n]; omega)
  have hreflect (s : ℂ) : P.Λ (2 - s) = P.ε * P.Λ s := by
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
  refine no_global_factorization (c := Complex.log (α : ℂ))
    (fun s => (hL.1 s).differentiableAt) hP.differentiable_Λ P.hε hreflect ?_ hn hvalue hprod
  intro s hs
  rw [completed_eq_dirichlet E hα hP hIm hRe hs, hL.2 _ (by linarith),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'), mul_neg]

/-- The exact first hypothesis in the merged quadrature reduction is false. -/
theorem quadrature_H1_false :
    ¬ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2.H1 := by
  intro h
  let E : Affine ℚ := ⟨0, 0, 0, -1, 0⟩
  let : E.IsElliptic := E.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr (by
    norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]))
  obtain ⟨α, L, G, P, hα, hL, _, _, hP, hk, hSelf, hprod, hIm, hRe⟩ := h E
  exact exact_completion_obstruction E hα hL hP hk hSelf hprod hIm hRe

end WeakBSDCompletionFactor

#print axioms WeakBSDCompletionFactor.quadrature_H1_false
