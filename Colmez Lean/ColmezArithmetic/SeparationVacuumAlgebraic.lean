import ColmezArithmetic.SeparationVacuumPullback

/-!
# Algebraicity of the normalized Taylor series

An algebraic pullback by multiplication by 2N, measured relative to
the descended frame, gives algebraic coefficients on the original
torus. We pass from one cell to all cells by the integral product
formula. Signed translations contribute only roots of unity.
-/

noncomputable section
open New New.Space New.stdLattice NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {I J : Type} {K : Subfield ℂ} {F : MvPowerSeries I ℂ}

theorem DefinedOver.rename [Fintype I] (h : DefinedOver K F) (e : I → J) :
    DefinedOver K (F.rename e) := by
  intro d
  rw [coeff_rename]
  exact sum_mem fun _ _ => h _

theorem DefinedOver.unscale {b : ℂ} (hb : b ≠ 0) (hk : b ∈ K)
    (h : DefinedOver K (rescale (fun _ => b) F)) : DefinedOver K F := by
  intro d
  have he := h d
  rw [coeff_rescale] at he
  let c := d.prod fun _ i => b ^ i
  have hc : c ∈ K := prod_mem fun _ _ => pow_mem hk _
  have hc' : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hb
  exact (mul_div_cancel_left₀ (coeff d F) hc') ▸ K.div_mem he hc

theorem line_rescale [Fintype I] (b : ℂ) (v : I → ℂ) (F : MvPowerSeries I ℂ) :
    line v (rescale (fun _ => b) F) = line (b • v) F := by
  rw [line, line, rescale_rescale]
  rfl

theorem finite_order {c : ℂ} (hc : IsOfFinOrder c) : c ∈ algebraics := by
  obtain ⟨n,hn,he⟩ := hc.exists_pow_eq_one
  apply mem_algebraicClosure_iff.mpr
  exact IsAlgebraic.of_pow hn (by rw [he]; exact isAlgebraic_one)

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {X : Over (Spec (of (𝓞 L)))} [AddObj X] {H : IntegralSection X}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ) {c : ℂ} {b : ℝ}

theorem IntegralSection.Chart.algebraic (h : C.DivisionLaw ρ C' s t) (hc : C.Reading c b)
    (z : 𝔸f E) : DefinedOver algebraics ((stdSpace E Unit).jetSeriesPi s (primitive E c z)) := by
  obtain ⟨F,G,hg,h⟩ := h
  let x : Unit → 𝔸f E := fun _ => z
  obtain ⟨N,hN,hx⟩ := denominator x
  obtain ⟨u,hu⟩ := rational_approx x hN
  obtain ⟨_,P,_,hp,hs,_⟩ := h N hN u (hu.torsion hx)
  have hN' : 2 * (N : ℂ) ∈ algebraics := by
    exact mul_mem (by norm_num)
      (natCast_mem _ _)
  apply DefinedOver.unscale (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN)) hN'
  have he : rescale (fun _ => 2 * (N : ℂ)) ((stdSpace E Unit).jetSeriesPi s (primitive E c z)) =
      rename (fun i : InfinitePlace E => (i,())) (P * F ^ ((2 * N) ^ 2)) := by
    refine lines_determine fun v => ?_
    rw [line_rescale, line_rename]
    have he := hs v
    rw [C.taylor_eq hc, shiftedSeries_eq hx hu] at he
    exact he
  rw [he]
  exact (hp.mul (hg.descend.1.pow _)).rename _

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]

theorem product_algebraic (h : ∀ z : 𝔸f E,
    DefinedOver algebraics ((stdSpace E Unit).jetSeriesPi s (primitive E c z)))
    (x : n → 𝔸f E) : DefinedOver algebraics (V.jetSeriesPi s
      (V.ϱ (finVec x) (c ^ Fintype.card n • V.vacElem))) := by
  intro d
  have hp : (∏ i, coeff (slice d i)
      ((stdSpace E Unit).jetSeriesPi s (primitive E c (x i)))) ∈ algebraics :=
    prod_mem fun i _ => h _ _
  simpa only [primitive, map_smul, coeff_prod V, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using hp

theorem signed_algebraic (h : ∀ z : 𝔸f E,
    DefinedOver algebraics ((stdSpace E Unit).jetSeriesPi s (primitive E c z)))
    (x : n → 𝔸f E) : DefinedOver algebraics (V.jetSeriesPi s
      (V.finHeisenbergOp x (c ^ Fintype.card n • V.vacElem))) := by
  intro d
  change coeff d (V.jetSeriesPi s
    (semichar x • V.ϱ (finVec x) (c ^ Fintype.card n • V.vacElem))) ∈ algebraics
  rw [map_smul (V.jetSeriesPi s), map_smul (coeff d), smul_eq_mul]
  exact mul_mem (finite_order (isOfFinOrder_semichar x)) (product_algebraic s V h x d)

end Colmez.Vacuum
