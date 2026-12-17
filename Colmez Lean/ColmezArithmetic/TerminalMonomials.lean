import ColmezArithmetic.TerminalLocalShift
import Lib.Weil.CompactLift.ThetaKernelDefs

/-!
# Integral differential symbols

Pass from individual derivatives to Schur symbols over the valuation
ring. The proof by monomial induction follows Axiom Math, revision
c578e9b1, Apache 2.0, New/Derivatives/Vacuum/MarkedJetIntegrality.lean,
lines 113–159. We work on the original complex series.
-/
noncomputable section
open New MvPowerSeries NumberField Matrix
open scoped Classical
namespace Colmez.Terminal
variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {I : Type}

def Monomials (F : MvPowerSeries I ℂ) : Prop :=
  ∀ a, ‖ιₚ (jet ℂ (MvPolynomial.monomial a 1) F)‖ ≤ 1

namespace Monomials
variable {F : MvPowerSeries I ℂ}

theorem rescale (h : Monomials (p := p) F) {t : I → ℂ} (ht : ∀ i, ‖ιₚ (t i)‖ ≤ 1) :
    Monomials (p := p) (MvPowerSeries.rescale t F) := by
  intro a
  have he : ‖ιₚ (a.prod fun i j => t i ^ j)‖ ≤ 1 := by
    rw [Finsupp.prod,map_prod,norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ht i)
  have hb := h a
  rw [jet_monomial, one_mul] at hb
  rw [jet_monomial,one_mul,coeff_rescale,mul_left_comm,map_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hb

theorem polynomial (h : Monomials (p := p) F) (Q : MvPolynomial I (embValRing (p := p))) :
    ‖ιₚ (jet ℂ (Q.map (embValRing (p := p)).subtype) F)‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial a z =>
    have hb := h a
    rw [jet_monomial,one_mul] at hb
    rw [MvPolynomial.map_monomial,jet_monomial,mul_assoc,map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.property).trans hb
  | add Q Q' hQ hQ' =>
    rw [map_add,map_add,LinearMap.add_apply,map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hQ hQ')

theorem schur_le {m n : Type} [Fintype I] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {κ : I → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    {G : MvPowerSeries (I × m × n) ℂ} (h : Monomials (p := p) G)
    (r : WeylIndex m κ) (s : WeylIndex n κ) : ‖ιₚ (schurJet κ G r s)‖ ≤ 1 := by
  let z (i : I) : Matrix m n (MvPolynomial (I × m × n) (embValRing (p := p))) :=
    Matrix.of fun d x => MvPolynomial.X (i,d,x)
  have he := h.polynomial (schur κ z r s)
  rw [map_schur hκ] at he
  simp only [z,Matrix.of_apply,MvPolynomial.map_X] at he
  exact he

end Monomials
end Colmez.Terminal
