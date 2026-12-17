import ColmezArithmetic.TerminalRestriction

/-!
# Direct expansions before restriction

Keep the final coordinate vector intact through the class sum.
An integral linear functional on the full vector applies only to
the coefficient vector of each term. The vacuum estimates and all
the scalar factors are unchanged.
-/

noncomputable section
open New NumberField Finset Matrix
open scoped Classical Matrix
namespace Colmez.Terminal

structure DirectFamily (N : ℕ) [Fact N.Prime] (t f b : ℕ) {J : Type} (v : J → PadicAlgCl N) where
  X : Type
  terms : ℕ
  width : Fin (2 * t) → ℕ
  width_le : ∀ j, width j ≤ b
  ψ : AddChar (Fin f → ZMod N) (PadicAlgCl N)
  nontrivial : ∀ p, ∃ x, ψ (Pi.single p x) ≠ 1
  integral : Fin (2 * t) → Set X
  column : ∀ j, X → Fin (width j) → Fin f → ZMod N
  last : ∀ j, Fin (width j) → Fin f → ZMod N
  lift : Fin terms → Fin (2 * t) → (X → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N
  vacuum : ∀ i j y, ‖lift i j (columnMode ψ (integral j) (column j) y)‖ ≤ 1
  coeff : Fin terms → J → PadicAlgCl N
  coeff_le : ∀ i k, ‖coeff i k‖ ≤ 1
  pairScalar : ℕ → PadicAlgCl N
  pair_le : ∀ j < t, ‖pairScalar j‖ ≤ (N : ℝ) ^ (2 * f * b)
  γ : ℕ → PadicAlgCl N
  gamma_le : ∀ j < 2 * t, ‖γ j‖ ≤ 1
  middleRank : ℕ → ℕ
  identity : v =
    (∏ j ∈ Finset.range t, pairScalar j * (((N ^ middleRank j - 1) ^ f : ℕ) : PadicAlgCl N) *
      ∏ i ∈ Finset.range (2 * j + 2), γ i) •
    ∑ i, (∏ j, lift i j (columnDatum (PadicAlgCl N) (integral j) (column j) (last j))) • coeff i

variable {N t f b : ℕ} [Fact N.Prime] {J : Type} {v : J → PadicAlgCl N}

def DirectFamily.apply (w : DirectFamily N t f b v)
    (u : (J → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N)
    (hu : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖u v‖ ≤ 1) :
    DirectExpansion N t f b (u v) where
  X := w.X
  terms := w.terms
  width := w.width
  width_le := w.width_le
  ψ := w.ψ
  nontrivial := w.nontrivial
  integral := w.integral
  column := w.column
  last := w.last
  lift := w.lift
  vacuum := w.vacuum
  coeff i := u (w.coeff i)
  coeff_le i := hu _ (w.coeff_le i)
  pairScalar := w.pairScalar
  pair_le := w.pair_le
  γ := w.γ
  gamma_le := w.gamma_le
  middleRank := w.middleRank
  identity := by
    conv_lhs => rw [w.identity]
    rw [map_smul, map_sum, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

end Colmez.Terminal

namespace Colmez.Arch.Restriction
variable {I n n' : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {d : Restriction I} {ι : n ⊕ Unit ≃ n'}
    {B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ}
    {N t f b : ℕ} [Fact N.Prime]

/-- The ordinary output entry has a direct expansion if the adapted
input vector has one. The ratio of the two weight factors is a unit. -/
theorem restriction_direct (he : d.Equivariant ι B)
    (g : I → GL n (PadicAlgCl N)) (s : I → (PadicAlgCl N)ˣ) (x : I → GL n' (PadicAlgCl N))
    (hx : ∀ i, (x i).val = New.GL.blockScalar (fun _ : I => ι) (fun i => (g i).val)
      (fun i => (s i).val) i)
    (z : I → PadicAlgCl N) (hs : ∀ i, ‖(s i : PadicAlgCl N)‖ = ‖z i‖⁻¹)
    (v : WeylIndex n' d.input → PadicAlgCl N)
    (w : Terminal.DirectFamily N t f b (weylRep d.input d.twist x *ᵥ v))
    (i : WeylIndex n d.output) :
    Nonempty (DirectExpansion N t f b ((weylRep d.output d.twist g *ᵥ
       ((∏ k, z k ^ ((d.m : ℤ) * d.H - d.singles k)) •
         (B.map (Int.cast : ℤ → PadicAlgCl N) *ᵥ v))) i)) := by
  let a := ∏ k, z k ^ ((d.m : ℤ) * d.H - d.singles k)
  let u := ∏ k, s k ^ ((d.singles k : ℤ) - d.m * d.H)
  have ha : ‖(u : PadicAlgCl N)‖ = ‖a‖ := by
    simpa only [neg_sub] using Terminal.norm_twist (fun k => (d.singles k : ℤ) - d.m * d.H) s z hs
  have hq : ‖a / (u : PadicAlgCl N)‖ = 1 := by
    rw [norm_div, ← ha, div_self (norm_ne_zero_iff.mpr (Units.ne_zero u))]
  let T := B.map (Int.cast : ℤ → PadicAlgCl N)
  let L : (WeylIndex n' d.input → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N :=
    (a / (u : PadicAlgCl N)) • ((LinearMap.proj i).comp T.mulVecLin)
  have hl (y : WeylIndex n' d.input → PadicAlgCl N) (hy : ∀ k, ‖y k‖ ≤ 1) : ‖L y‖ ≤ 1 := by
    change ‖(a / (u : PadicAlgCl N)) • (T *ᵥ y) i‖ ≤ 1
    rw [norm_smul, hq, one_mul]
    exact (ultra_mulVec_le T y zero_le_one zero_le_one
      (fun j k => IsUltrametricDist.norm_intCast_le_one _ (B j k)) hy i).trans_eq (one_mul _)
  have hL : L (weylRep d.input d.twist x *ᵥ v) =
      (weylRep d.output d.twist g *ᵥ (a • (T *ᵥ v))) i := by
    change a / (u : PadicAlgCl N) * (T *ᵥ weylRep d.input d.twist x *ᵥ v) i = _
    rw [mulVec_mulVec, show T * weylRep d.input d.twist x =
      u • (weylRep d.output d.twist g * T) from he _ g s x hx, Units.smul_def,
      smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (Units.ne_zero u),
      mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_mulVec]
  rw [← hL]
  exact ⟨w.apply L hl⟩

end Colmez.Arch.Restriction
