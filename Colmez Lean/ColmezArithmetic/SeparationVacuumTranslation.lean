import ColmezArithmetic.SeparationVacuumTorsion

/-!
# The normalized lift over a half displacement

Inversion and translation can each be read up to an arbitrary
central scalar. Their commutator is the exact analytic translation
over twice the displacement. For a point of denominator N the
chosen half displacement is killed by (2N)² on the period torus.
-/

noncomputable section
open New New.Space NumberField
open scoped Classical
namespace Colmez.Vacuum

section Operators
variable {V : Type} [FinComplexSpace V]

def reflect : Module.End ℂ (V → ℂ) where
  toFun f z := f (-z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_reflect (B : RealComplexForm V) (w : V) (f : V → ℂ) :
    B.thetaShift w (reflect f) = B.thetaShift (w + w) (reflect (B.thetaShift w f)) := by
  funext z
  change Complex.exp _ * f (-(z+w)) = Complex.exp _ *
    (Complex.exp (-(B w (-(z+(w+w))) + B w w / 2)) * f (-(z+(w+w)) + w))
  rw [← mul_assoc, ← Complex.exp_add, show -(z+(w+w)) + w = -(z+w) by abel]
  congr 2
  simp only [map_add, map_neg, _root_.add_apply]
  ring

def normalized {R : Type 1} (G J : Equiv.Perm R) (r : R) := G (J (G.symm (J.symm r)))

theorem normalized_shift {R : Type 1} (B : RealComplexForm V) (w : V)
    (P : R → V → ℂ) (G J : Equiv.Perm R)
    (hG : ∃ c : ℂ, ∀ r, P (G r) = c • B.thetaShift w (P r))
    (hJ : ∃ d : ℂ, ∀ r, P (J r) = d • reflect (P r)) (s : R) :
    P (normalized G J s) = B.thetaShift (w+w) (P s) := by
  obtain ⟨c,hc⟩ := hG
  obtain ⟨d,hd⟩ := hJ
  let r := G.symm (J.symm s)
  have he := hd (G r)
  rw [hc r] at he
  rw [show G r = J.symm s from G.apply_symm_apply _, J.apply_symm_apply] at he
  change P (G (J r)) = _
  rw [hc, hd, he, map_smul, map_smul, map_smul, map_smul, shift_reflect, smul_comm c d]

theorem shift_pull (B : RealComplexForm V) (Q : V →L[ℂ] V) (v : V) (f : V → ℂ) :
    thetaShift (B.pullForm Q) v (f ∘ Q) = B.thetaShift (Q v) f ∘ Q := by
  funext z
  simp only [thetaShift_apply, Function.comp_apply, map_add, pullForm_apply_apply]

end Operators

abbrev TorusSpace (E : Type) [Field E] [CMType E] := InfinitePlace E × Unit → ℂ

variable {E : Type} [Field E] [CMType E] [WeilData E]

def multiplication (E : Type) [Field E] [CMType E] (N : ℕ) :
    TorusSpace E →L[ℂ] TorusSpace E :=
  (2 * N) • ContinuousLinearMap.id ℂ _

def halfPoint (N : ℕ) (u : Unit → E) : TorusSpace E :=
  ((↑(4 * N : ℕ) : ℂ)⁻¹) • realImage (-u)

variable {N : ℕ} (hN : N ≠ 0) (u : Unit → E)

include hN in
theorem clear_half : (4 * N) • halfPoint N u = realImage (-u) := by
  rw [halfPoint, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide : 4 ≠ 0) hN))]

include hN in
theorem double_half : multiplication E N (halfPoint N u + halfPoint N u) = realImage (-u) := by
  change (2 * N) • (halfPoint N u + halfPoint N u) = _
  rw [← two_nsmul, ← mul_smul, show 2 * N * 2 = 4 * N by ring, clear_half hN]

include hN in
theorem half_torsion (hu : N • u ∈ idealLattice E Unit) :
    (2 * N) ^ 2 • halfPoint N u ∈ realLattice E Unit := by
  rw [show (2 * N)^2 = N * (4 * N) by ring, mul_smul, clear_half hN]
  refine mem_realLattice.mpr ⟨-(N • u), neg_mem hu, ?_⟩
  change realImageHom (-(N • u)) = N • realImageHom (-u)
  rw [map_neg, map_nsmul, map_neg, smul_neg]

include hN in
theorem normalized_pullback {R : Type 1} (P : R → TorusSpace E → ℂ) (G J : Equiv.Perm R)
    (hG : ∃ c : ℂ, ∀ r, P (G r) = c •
      thetaShift (pullForm (multiplication E N) (fockForm _)) (halfPoint N u) (P r))
    (hJ : ∃ d : ℂ, ∀ r, P (J r) = d • reflect (P r)) (s : R)
    (f : TorusSpace E → ℂ) (hs : P s = f ∘ multiplication E N) :
    P (normalized G J s) = ratShift (-u) f ∘ multiplication E N := by
  rw [normalized_shift _ _ P G J hG hJ, hs, shift_pull, double_half hN]
  rfl

end Colmez.Vacuum
