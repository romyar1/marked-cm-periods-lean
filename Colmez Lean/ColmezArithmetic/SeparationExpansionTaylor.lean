import ColmezArithmetic.SeparationVacuumTaylor
import Lib.General.Analysis.MeanValueAndTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic fourth roots of rigidified frames

The construction of the multivariate Taylor series from the
diagonal evaluations of the iterated derivatives is adapted from
Axiom Math, revision c578e9b1, Apache 2.0,
`New/Derivatives/Vacuum/TaylorPoint.lean`, lines 30–134.
We use it for a fourth root at an ordinary nonzero frame.
-/

noncomputable section
namespace Colmez.Vacuum
open New MvPowerSeries Filter Finset
open scoped Topology Nat
variable {X : Type} [Fintype X]

section Polynomial

variable [DecidableEq X]

/-! ### The Taylor series of an analytic function of several variables -/

/-- The total degree of an exponent, as the value at `()` of its image under the map of the
variables to one variable. -/
private abbrev totalDeg (d : X →₀ ℕ) : ℕ := Finsupp.mapDomain (fun _ : X ↦ ()) d ()

/-- The polynomial `w ↦ q (w, …, w)` of a multilinear form `q` in `n` vectors. -/
private def diagPoly (n : ℕ) (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ) :
    MvPolynomial X ℂ :=
  ∑ f : Fin n → X, MvPolynomial.C (q fun k ↦ Pi.single (f k) 1) * ∏ k, MvPolynomial.X (f k)

private lemma eval_diagPoly (n : ℕ) (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ)
    (w : X → ℂ) : MvPolynomial.eval w (diagPoly n q) = q fun _ ↦ w := by
  have hw : (fun _ : Fin n ↦ w) = fun _ ↦ ∑ i, w i • (Pi.single i (1 : ℂ) : X → ℂ) := by
    funext k
    exact pi_eq_sum_univ' w
  rw [hw, q.map_sum]
  simp only [diagPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [q.map_smul_univ, smul_eq_mul, mul_comm]

private lemma coeff_diagPoly_eq_zero (n : ℕ)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ) {d : X →₀ ℕ}
    (hd : totalDeg d ≠ n) : (diagPoly n q).coeff d = 0 := by
  rw [diagPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have h_mono : (∏ k, MvPolynomial.X (f k) : MvPolynomial X ℂ) =
      MvPolynomial.monomial (∑ k, Finsupp.single (f k) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have h_ne : (∑ k, Finsupp.single (f k) 1) ≠ d := by
    rintro rfl
    refine hd ?_
    simp [totalDeg, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  simp [h_mono, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, h_ne]

end Polynomial

/-- The Taylor coefficients on a line through `0` of a function analytic at `0`, by its iterated
derivatives at `0`. -/
private lemma coeff_taylorAtZero_line {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (v : X → ℂ)
    (n : ℕ) : PowerSeries.coeff n (taylorAtZero fun c : ℂ ↦ h (c • v)) =
      (n ! : ℂ)⁻¹ * iteratedFDeriv ℂ n h 0 fun _ ↦ v := by
  let g : ℂ →L[ℂ] (X → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  have hg (c : ℂ) : g c = c • v := rfl
  let s : Set (X → ℂ) := {x | AnalyticAt ℂ h x}
  have hs : IsOpen s := isOpen_analyticAt ℂ h
  have h0 : (0 : X → ℂ) ∈ s := hh
  have hg0 : g 0 ∈ s := by rwa [hg, zero_smul]
  have hcd : ContDiffOn ℂ (n : WithTop ℕ∞) h s :=
    AnalyticOnNhd.contDiffOn (fun x hx ↦ hx) hs.uniqueDiffOn
  have h_comp := g.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn
    (hs.preimage g.continuous).uniqueDiffOn hg0 (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hs.preimage g.continuous) hg0,
    iteratedFDerivWithin_of_isOpen n hs hg0] at h_comp
  have h_deriv : iteratedDeriv n (fun c : ℂ ↦ h (c • v)) 0 = iteratedFDeriv ℂ n h 0 fun _ ↦ v := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℂ n (h ∘ g) 0) (fun _ ↦ 1) = _
    rw [h_comp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hg, zero_smul]
    simp [hg]
  rw [coeff_taylorAtZero, h_deriv, div_eq_inv_mul]

/-- **The Taylor series of an analytic function of several variables.** A function analytic at `0`
has a formal power series whose restriction to every line through `0` is the Taylor series at `0`
of the restriction of the function to that line. -/
theorem exists_lineTaylor {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ S : MvPowerSeries X ℂ, ∀ v : X → ℂ,
      line v S = taylorAtZero fun c : ℂ ↦ h (c • v) := by
  classical
  let q (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ :=
    (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n h 0
  let S : MvPowerSeries X ℂ := fun d ↦ (diagPoly (totalDeg d) (q (totalDeg d))).coeff d
  refine ⟨S, fun v ↦ PowerSeries.ext fun n ↦ ?_⟩
  let deg : (X →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- the exponents of total degree `n`
  let A : Finset (X →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (Finsupp.single () n)).toFinset
  have hA (d : X →₀ ℕ) : d ∈ A ↔ totalDeg d = n := by
    simp only [A, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, deg, totalDeg]
    refine ⟨fun h ↦ by rw [h, Finsupp.single_eq_same], fun h ↦ Finsupp.ext fun u ↦ ?_⟩
    rw [Finsupp.single_eq_same, h]
  have h_eval : (S.truncFinset ℂ A).eval v =
      (rename (fun _ : X ↦ ()) (rescale v S)).coeff (Finsupp.single () n) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  -- the part of `S` of degree `n` is the polynomial of the `n`-th derivative
  have h_trunc : S.truncFinset ℂ A = diagPoly n (q n) := by
    ext d
    by_cases hd : d ∈ A
    · rw [coeff_truncFinset_of_mem S hd]
      change (diagPoly (totalDeg d) (q (totalDeg d))).coeff d = _
      rw [(hA d).1 hd]
    · rw [coeff_truncFinset_eq_zero S hd, coeff_diagPoly_eq_zero n (q n) fun h ↦ hd ((hA d).2 h)]
  rw [coeff_taylorAtZero_line hh]
  change (rename (fun _ : X ↦ ()) (rescale v S)).coeff (Finsupp.single () n) = _
  rw [← h_eval, h_trunc, eval_diagPoly]
  rfl

lemma taylor_eq_of_germ {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorAtZero f = taylorAtZero g := by
  ext n
  rw [coeff_taylorAtZero,coeff_taylorAtZero,h.iteratedDeriv_eq]

lemma line_constant (v : X → ℂ) (P : MvPowerSeries X ℂ) :
    PowerSeries.constantCoeff (line v P) = P.constantCoeff := by
  change constantCoeff (rename (fun _ : X => ()) (rescale v P)) = _
  rw [constantCoeff_rename,← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
  simp

lemma frame_root {f : (X → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1) :
    ∃ P : MvPowerSeries X ℂ, P.constantCoeff = 1 ∧
      ∀ v : X → ℂ, taylorAtZero (fun c : ℂ => f (c • v)) = line v P ^ 4 := by
  let u (z : X → ℂ) := Complex.exp (Complex.log (f z) / 4)
  have hu : AnalyticAt ℂ u 0 :=
    ((hf.clog (by rw [h0]; exact Complex.one_mem_slitPlane)).div_const).cexp
  obtain ⟨P,hP⟩ := exists_lineTaylor hu
  refine ⟨P,?_,fun v => ?_⟩
  · rw [← line_constant 0,hP,constantCoeff_taylorAtZero]
    simp [u,h0]
  have hv : AnalyticAt ℂ (fun c : ℂ => c • v) 0 := by fun_prop
  have huc : AnalyticAt ℂ (fun c : ℂ => u (c • v)) 0 :=
    (show AnalyticAt ℂ u ((0 : ℂ) • v) by simpa using hu).comp (f := fun c : ℂ => c • v) hv
  rw [hP,← taylorAtZero_pow huc]
  apply taylor_eq_of_germ
  have ht : Tendsto (fun c : ℂ => c • v) (𝓝 0) (𝓝 0) := by
    simpa using hv.continuousAt.tendsto
  filter_upwards [ht.eventually (hf.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero))]
    with c hc
  dsimp only [u]
  rw [← Complex.exp_nat_mul,show ((4 : ℕ) : ℂ) * (Complex.log (f (c • v)) / 4) =
    Complex.log (f (c • v)) by push_cast; ring,Complex.exp_log hc]

end Colmez.Vacuum
