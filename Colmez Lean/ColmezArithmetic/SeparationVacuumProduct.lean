import ColmezArithmetic.SeparationVacuumJets
import Lib.Weil.Construction.CanonicalTheta

/-!
# Product of the rank-one vacuum Taylor coefficients

The finite translation factorization follows the pointwise argument
of Axiom Math, revision c578e9b1, `PhysicalThetaTransport.lean`.
For jets we apply Fubini directly to each integrated monomial.
-/

noncomputable section
open New New.Space New.stdLattice New.Fock NumberField Matrix Finset MeasureTheory
open scoped Classical Matrix
namespace Colmez.Vacuum
variable {I n : Type} [Fintype I] [Fintype n]

def col (z : I × n → ℂ) (i : n) (p : I × Unit) := z (p.1,i)

theorem integral_cols (f : n → (I × Unit → ℂ) → ℂ) :
    (∫ z : I × n → ℂ, ∏ i, f i (col z i) ∂normalizedVolume (I × n)) =
      ∏ i, ∫ z : I × Unit → ℂ, f i z ∂normalizedVolume (I × Unit) := by
  let e : I × n ≃ n × I × Unit :=
    ⟨fun p => (p.2,p.1,()), fun p => (p.2.1,p.1), fun _ => rfl, fun _ => rfl⟩
  let b := MeasurableEquiv.piCongrLeft (fun _ => ℂ) e
  have hm : Measure.map b (normalizedVolume (I × n)) = normalizedVolume (n × I × Unit) := by
    rw [normalizedVolume, normalizedVolume, Measure.map_smul _ b.measurable.aemeasurable,
      (volume_measurePreserving_piCongrLeft (fun _ => ℂ) e).map_eq, Fintype.card_congr e]
  rw [← integral_fintype_prod_eq_prod f, pi_normalizedVolume, integral_map_equiv,
    ← hm, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  refine prod_congr rfl fun i _ => congrArg (f i) ?_
  funext p
  exact (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℂ) z (p.1,i)).symm

variable {E : Type} [Field E] [CMType E] [WeilData E] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]

theorem value_prod (x : n → 𝔸f E) (y : n → 𝔸 E) :
    (V.ϱ (finVec x) V.vacElem) y =
      ∏ i : n, ((stdSpace E Unit).ϱ (finVec fun _ : Unit => x i)
        (stdSpace E Unit).vacElem) (fun _ : Unit => y i) := by
  have hε := Space.IsStd.signs_eq_one V
  subst ε
  simp only [Space.rho_apply]
  rw [prod_mul_distrib]
  congr 1
  · simp only [adelicHeisenberg, stdForm_one, one_mulVec, dotProduct, Pi.star_apply,
      Fintype.sum_unique, mul_sum, AddChar.map_sum_eq_prod]
    rw [Circle.coe_prod]
    rfl
  · rw [V.vacElem_apply_eq_prod_lineTheta
      (fun γ => by simp [Space.vecAtPoint, Space.IsStd.point_eq_one, signedSpace])]
    refine prod_congr rfl fun i _ => ?_
    rw [(stdSpace E Unit).vacElem_apply_eq_prod_lineTheta
      (fun γ => by simp [Space.vecAtPoint, stdSpace, signedSpace]), Fintype.prod_unique]
    rfl

def slice (a : I × n →₀ ℕ) (i : n) : I × Unit →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => a (p.1,i))

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem slice_apply (a : I × n →₀ ℕ) (i : n) (p : I × Unit) :
    slice a i p = a (p.1,i) := rfl

omit [DecidableEq n] in
private theorem vac_prod (z : I × n → ℂ) :
    realVac z = ∏ i : n, realVac (col z i) := by
  simp only [realVac, ← Complex.exp_sum, ← sum_div, ← sum_neg_distrib,
    dotProduct, Fintype.sum_prod_type_right, Fintype.sum_unique]
  rfl

private theorem powers {J : Type} [Fintype J] (a : J →₀ ℕ) (z : J → ℂ) :
    (a.prod fun p k => z p ^ k) = ∏ p, z p ^ a p := Finsupp.prod_fintype a _ (by simp)

private theorem factorials {J : Type} [Fintype J] (a : J →₀ ℕ) :
    (a.prod fun _ k => (k.factorial : ℂ)) = ∏ p, ((a p).factorial : ℂ) :=
  Finsupp.prod_fintype a _ (by simp)

omit [WeilData E] in
include V in
private theorem poly_prod (a : InfinitePlace E × n →₀ ℕ) (z : InfinitePlace E × n → ℂ) :
    polyVector (realSigns E ε) (MvPolynomial.monomial a 1) z =
      ∏ i : n, polyVector (realSigns E (1 : Unit → ℤˣ))
        (MvPolynomial.monomial (slice a i) 1) (col z i) := by
  have he := Space.IsStd.signs_eq_one V
  subst ε
  simp only [polyVector_apply, MvPolynomial.eval_monomial, one_mul, prod_mul_distrib,
    powers, Fintype.prod_prod_type_right, Fintype.prod_unique,
    holomorphicCoord_eq, realSigns, slice_apply]
  rw [vac_prod z]
  rfl

private theorem theta_prod (x : n → 𝔸f E) (a : InfinitePlace E × n →₀ ℕ) :
    V.θ (V.integrated (polyVector (realSigns E ε) (MvPolynomial.monomial a 1))
      (V.ϱ (finVec x) V.vacElem)) =
      ∏ i : n, (stdSpace E Unit).θ ((stdSpace E Unit).integrated
        (polyVector (realSigns E 1) (MvPolynomial.monomial (slice a i) 1))
        ((stdSpace E Unit).ϱ (finVec fun _ : Unit => x i) (stdSpace E Unit).vacElem)) := by
  simp only [theta_integrated]
  rw [← integral_cols]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  erw [poly_prod V, value_prod V, prod_mul_distrib]
  rfl

theorem coeff_prod (s : InfinitePlace E → ℂ) (x : n → 𝔸f E) (a : InfinitePlace E × n →₀ ℕ) :
    MvPowerSeries.coeff a (V.jetSeriesPi s (V.ϱ (finVec x) V.vacElem)) =
      ∏ i : n, MvPowerSeries.coeff (slice a i)
        ((stdSpace E Unit).jetSeriesPi s
          ((stdSpace E Unit).ϱ (finVec fun _ : Unit => x i) (stdSpace E Unit).vacElem)) := by
  simp only [MvPowerSeries.coeff_apply, jetSeriesPi_apply, prod_mul_distrib, prod_div_distrib]
  refine congrArg₂ (· * ·) ?_ (theta_prod V x a)
  simp only [factorials, Fintype.prod_prod_type_right,
    Fintype.prod_unique, slice_apply]

end Colmez.Vacuum
