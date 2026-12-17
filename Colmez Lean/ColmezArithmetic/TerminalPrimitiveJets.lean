import ColmezArithmetic.TerminalMonomials
import ColmezArithmetic.SeparationVacuumAscent

/-!
# Unbounded-order ordinary estimates from one translated section

Factor the factorial-weighted coefficients as products of rank-one
derivatives, then pass to the valuation-ring span. The central phase
has finite order and introduces no loss.
-/
noncomputable section
open New New.Space New.stdLattice Matrix Finset NumberField MvPowerSeries
open scoped Classical
namespace Colmez.Terminal
open Vacuum
variable {E n : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {d : 𝔸f E} {t : InfinitePlace E → ℂ} {c : ℂ}

def OneVariable (d : 𝔸f E) (t : InfinitePlace E → ℂ) (c : ℂ) : Prop :=
  ∀ z : 𝔸f E, (fun _ : Unit => z) ∈ localPeriods Unit p d →
    Monomials (p := p) ((stdSpace E Unit).jetSeriesPi t (primitive E c z))

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]

private theorem derivative_product (t : InfinitePlace E → ℂ) (c : ℂ) (x : n → 𝔸f E)
    (a : InfinitePlace E × n →₀ ℕ) :
    jet ℂ (MvPolynomial.monomial a 1)
      (V.jetSeriesPi t (V.ϱ (finVec x) (c ^ Fintype.card n • V.vacElem))) =
    ∏ i, jet ℂ (MvPolynomial.monomial (slice a i) 1)
      ((stdSpace E Unit).jetSeriesPi t (primitive E c (x i))) := by
  simp only [jet_monomial,one_mul,prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [Finsupp.prod_fintype,Fintype.prod_prod_type_right]
  · simp only [primitive,map_smul,coeff_prod V,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

theorem derivative_shift (h : OneVariable (p := p) d t c) {x : n → 𝔸f E}
    (hx : x ∈ localPeriods n p d) :
    Monomials (p := p)
      (V.jetSeriesPi t (V.finHeisenbergOp x (c ^ Fintype.card n • V.vacElem))) := by
  intro a
  have hu : ‖ιₚ (semichar x)‖ = 1 :=
    (ιₚ.toMonoidHom.isOfFinOrder (isOfFinOrder_semichar x)).norm_eq_one
  change ‖ιₚ (jet ℂ (MvPolynomial.monomial a 1)
    (V.jetSeriesPi t (semichar x • V.ϱ (finVec x) (c ^ Fintype.card n • V.vacElem))))‖ ≤ 1
  rw [map_smul (V.jetSeriesPi t),map_smul,smul_eq_mul,derivative_product,map_mul,norm_mul,
    hu,one_mul,map_prod,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    h (x i) (fun _ => hx i) (slice a i)

theorem derivative_span (h : OneVariable (p := p) d t c)
    {f : 𝒮 V} (hf : f ∈ shifts (p := p) V (c ^ Fintype.card n) d) :
    Monomials (p := p) (V.jetSeriesPi t f) := by
  intro a
  let L := (jet ℂ (MvPolynomial.monomial a 1)).comp (V.jetSeriesPi t)
  change ‖ιₚ (L f)‖ ≤ 1
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x,hx,rfl⟩ := hg
    exact derivative_shift V h hx a
  | zero => simp
  | add g g' _ _ hg hg' =>
    rw [map_add,map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg hg')
  | smul z g _ hg =>
    change ‖ιₚ (L ((z : ℂ) • g))‖ ≤ 1
    rw [map_smul,smul_eq_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.property).trans hg

end Colmez.Terminal
