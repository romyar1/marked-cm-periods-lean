import ColmezArithmetic.GoodUniversal
import ColmezArithmetic.GoodTrunc

/-!
# Additivity of the exit factor at arbitrary integral jets

The original comparisons need only have been given for scalars.
Interpolation and the nilpotence bound prove the comparison used
by the simultaneous matrix argument.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors PowerSeries

variable {p : ℕ} [Fact p.Prime] {F : PowerSeries ℂ_[p]} {σ J : Type}
    [Finite σ] [CommRing J] {H : ℕ}

theorem additive_specialization (h0 : coeff 0 F = 1)
    (ha : MatrixFactors.Additive (valRingCp p) F) (S : Subring J) (φ : ℂ_[p] →+* J)
    (hφ : ∀ a ∈ valRingCp p, φ a ∈ S) {x y : J} (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x ^ (H + 1) = 0) (hy' : y ^ (H + 1) = 0) (hz' : (x + y) ^ (H + 1) = 0) :
    let a := fun n => φ (coeff n F)
    Compared S (evaluate H a x * evaluate H a y) (evaluate H a (x + y)) := by
  let P := argPoly H φ F x * argPoly H φ F y * argPoly H φ F⁻¹ (x + y)
  have hu : P.eval 1 ∈ S := by
    apply eval_one_mem
    intro n
    rw [show (P : PowerSeries J) = ratio φ F x y by
      unfold P
      rw [Polynomial.coe_mul, Polynomial.coe_mul,
        coe_argPoly φ F hx', coe_argPoly φ F hy', coe_argPoly φ F⁻¹ hz']
      rfl]
    exact ratio_mem h0 ha S φ hφ hx hy n
  refine ⟨_, hu, ?_⟩
  rw [← eval_argPoly, ← eval_argPoly, ← eval_argPoly, ← Polynomial.eval_mul,
    ← Polynomial.eval_mul]
  unfold P
  rw [mul_assoc, cancel_argPoly φ F h0 hz', mul_one]

theorem jet_additive (h0 : coeff 0 F = 1)
    (ha : MatrixFactors.Additive (valRingCp p) F) (x : Jet σ ℂ_[p] H)
    (hx : x ∈ integralJets σ (valRingCp p) H) (nx : x ∈ nilradical (Jet σ ℂ_[p] H))
    (y : Jet σ ℂ_[p] H) (hy : y ∈ integralJets σ (valRingCp p) H)
    (ny : y ∈ nilradical (Jet σ ℂ_[p] H)) :
    let a := fun n => MatrixCongruence.jet (σ := σ) H (MvPowerSeries.C (coeff n F))
    Compared (integralJets σ (valRingCp p) H) (evaluate H a x * evaluate H a y)
      (evaluate H a (x + y)) := by
  let S := integralJets σ (valRingCp p) H
  exact additive_specialization h0 ha S ((MatrixCongruence.jet H).comp MvPowerSeries.C)
    (fun _ h => jet_C_mem h) hx hy (jet_pow_zero hx nx) (jet_pow_zero hy ny)
    (jet_pow_zero (S.add_mem hx hy) ((nilradical _).add_mem nx ny))

def factor {h : ℕ} (hh : 0 < h) (h0 : coeff 0 F = 1)
    (ha : MatrixFactors.Additive (valRingCp p) F)
    (hpw : PowerAdditive (valRingCp p) F (p ^ h)) :
    Factor σ (valRingCp p) H p := by
  have := residue_char (p := p)
  exact exitFactor hh h0 ha hpw (jet_additive h0 ha)

end Colmez.Local.Good
