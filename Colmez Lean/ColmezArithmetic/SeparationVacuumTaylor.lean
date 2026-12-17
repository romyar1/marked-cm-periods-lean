import Lib.Weil.Construction.ThetaDictionary
import Lib.General.Algebra.IntegralPowerSeries

/-!
# Taylor series along complex lines

The proofs of the integral differentiation, Taylor expansion and
uniqueness from lines adapt Axiom Math, revision c578e9b1,
`New/Derivatives/Vacuum/TightFrames.lean`, lines 1874–1950 and
1980–2000. We work in the general CM type, independent of parameters.
-/

noncomputable section
open New New.Space New.Fock NumberField MvPowerSeries MeasureTheory NormedSpace Finset
open scoped Classical
namespace Colmez.Vacuum

variable {I J : Type} [Fintype I] [Fintype J]

def line (v : I → ℂ) (F : MvPowerSeries I ℂ) : PowerSeries ℂ :=
  rename (fun _ : I => ()) (rescale v F)

theorem lines_determine {F G : MvPowerSeries I ℂ} (h : ∀ v, line v F = line v G) : F = G := by
  ext a
  let d : (I →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ => ()
  let A : Finset (I →₀ ℕ) := (Filter.TendstoCofinite.finite_preimage_singleton d (d a)).toFinset
  have ha : a ∈ A := by simp [A]
  have he (v : I → ℂ) (U : MvPowerSeries I ℂ) :
      (U.truncFinset ℂ A).eval v = coeff (d a) (line v U) := by
    simp [A, d, line, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have ht : F.truncFinset ℂ A = G.truncFinset ℂ A :=
    MvPolynomial.funext fun v => by rw [he, he, h]
  rw [← coeff_truncFinset_of_mem F ha, ← coeff_truncFinset_of_mem G ha, ht]

theorem line_subst (v : I → ℂ) (F : MvPowerSeries I ℂ) :
    line v F = F.subst fun p => v p • (PowerSeries.X : PowerSeries ℂ) := by
  simp [line, PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
    subst_smul, subst_X, hasSubst_of_constantCoeff_zero]

theorem line_map (σ : ℂ →+* ℂ) (v : I → ℂ) (F : MvPowerSeries I ℂ) :
    line (σ ∘ v) (F.map σ) = (line v F).map σ := by
  have h : rescale (σ ∘ v) (F.map σ) = (rescale v F).map σ := by
    ext a
    simp [coeff_rescale, Finsupp.prod]
  rw [line, line, h, rename_map]
  rfl

theorem line_rename (e : J → I) (v : I → ℂ) (F : MvPowerSeries J ℂ) :
    line v (rename e F) = line (v ∘ e) F := by
  have h : HasSubst (fun p => v p • (PowerSeries.X : PowerSeries ℂ)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp [PowerSeries.X]
  rw [line_subst, line_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) h]
  simp only [Function.comp_def, subst_X h]

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {V : Space E n 1}

private theorem differentiate (f : 𝒮 V) (L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => ∫ w : InfinitePlace E × n → ℂ,
        exp (t * L w) * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n)) 0 =
      ∫ w : InfinitePlace E × n → ℂ,
        L w ^ k * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n) := by
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  let H (t : ℂ) : ℂ := ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n)
  have hsum (t : ℂ) : HasSum (fun j : ℕ =>
      ∫ w, (t * L w) ^ j / j.factorial * g w ∂normalizedVolume (InfinitePlace E × n)) (H t) := by
    refine hasSum_integral_of_dominated_convergence
      (fun j w => (‖t‖ * (‖L‖ * ‖w‖)) ^ j / j.factorial * (‖realVac w‖ * (‖V.θ‖ * ‖f‖)))
      (by fun_prop [realVac]) (fun _ => .of_forall fun w => ?_) ?_ ?_
      (.of_forall fun w => (expSeries_div_hasSum_exp (t * L w)).mul_right (g w))
    · simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      grw [L.le_opNorm w, norm_apply_le]
    · simp [Summable.mul_right, expSeries_div_summable]
    · simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ, mul_assoc] using
        (integrable_exp_mul_realVac (‖t‖ * ‖L‖)).mul_const (‖V.θ‖ * ‖f‖)
  obtain ⟨r,hr⟩ : HasFPowerSeriesAt H (.ofScalars ℂ fun j : ℕ =>
      (∫ w, L w ^ j * g w ∂normalizedVolume (InfinitePlace E × n)) / j.factorial) 0 :=
    hasFPowerSeriesAt_iff.2 <| .of_forall fun t => by
      simpa [integral_const_mul, mul_pow, mul_assoc, div_eq_inv_mul, mul_left_comm] using hsum t
  change iteratedDeriv k H 0 = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n)
  simpa [iteratedDeriv, mul_div_cancel₀, k.factorial_ne_zero] using (hr.factorial_smul 1 k).symm

theorem line_jet {f : 𝒮 V} (hf : f ∈ V.finitePart) (a : InfinitePlace E → ℂ)
    (v : InfinitePlace E × n → ℂ) :
    line v (V.jetSeriesPi a f) =
      taylorAtZero (fun t : ℂ => entireTheta f (fun p => a p.1 * (t * v p))) := by
  have hline : line v (V.jetSeriesPi a f) =
      (V.jetSeriesPi a f).subst fun p : InfinitePlace E × n => linearSeries fun _ : Unit => v p := by
    rw [line_subst]
    simp [linearSeries, PowerSeries.X]
  rw [hline]
  symm
  ext k
  let L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ :=
    ∑ p, innerSLFlip ℂ (a p.1 * v p) ∘SL .proj p
  have hL (w : InfinitePlace E × n → ℂ) : L w = ∑ p, a p.1 * v p * star (w p) := by
    simp [L]
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  have he (t : ℂ) : entireTheta f (fun p => a p.1 * (t * v p)) =
      ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n) := by
    rw [entireTheta_eq_integral rfl (projReal_eq_self_of_mem_finitePart hf)]
    simp [hL, g, mul_sum, mul_assoc, mul_left_comm, Complex.exp_eq_exp_ℂ]
  let A : PowerSeries ℂ := (V.jetSeriesPi a f).subst fun p => linearSeries fun _ => v p
  have hjet : k.factorial * PowerSeries.coeff k A =
      ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := calc
    _ = jet ℂ (.X () ^ k) A := by
      simp [MvPolynomial.X_pow_eq_monomial, jet_monomial, PowerSeries.coeff]
    _ = jet ℂ ((∑ p, v p • .X p) ^ k) (V.jetSeriesPi a f) :=
      (jet_subst_linearSeries (.replicateCol Unit v) _ _).trans (by simp [linSubst])
    _ = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := by
      rw [jet_jetSeriesPi_eq_theta, theta_integrated]
      simp [hL, g, holomorphicCoord_eq, mul_assoc, mul_left_comm]
  rw [taylorAtZero, PowerSeries.coeff_mk, funext he, differentiate,
    ← hjet, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

end Colmez.Vacuum
