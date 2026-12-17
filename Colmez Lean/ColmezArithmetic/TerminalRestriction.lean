import ColmezArithmetic.ImageTheorem

/-!
# No terminal loss on restriction

At a split prime p the two conjugate generators cannot both vanish in
the same residue field. The last diagonal entry of the adapted inverse
therefore has norm equal to the reciprocal norm of the conjugate
generator. This removes its contribution for arbitrary integer weights.
-/
noncomputable section
open New NumberField Finset Matrix
open scoped Classical Matrix
namespace Colmez
namespace Terminal
variable {L : Type} [Field L] [CMType L] {p : ℕ} [hp : Fact p.Prime]

def lastUnit (σ : L →+* PadicAlgCl p) (z : 𝓞 L) : (PadicAlgCl p)ˣ :=
  if z ∈ (placeOfEmb σ).asIdeal then (Units.mk0 (p : PadicAlgCl p)
    (Nat.cast_ne_zero.mpr hp.out.ne_zero))⁻¹ else 1

set_option maxHeartbeats 550000 in
theorem lastUnit_norm (hs : SplitsCompletely L p) (σ : L →+* PadicAlgCl p)
    {z : 𝓞 L} (hz : z * star z = p) :
    ‖(lastUnit σ z : PadicAlgCl p)‖ = ‖σ z‖⁻¹ := by
  unfold lastUnit
  split
  next he =>
    have h : star z ∉ (placeOfEmb σ).asIdeal := by
      intro he'
      have h₁ : (p : 𝓞 L) ∈ (placeOfEmb σ).asIdeal :=
        hz ▸ Ideal.mul_mem_right (star z) _ he
      apply hs.notMem_sq h₁
      rw [sq, ← hz]
      exact Ideal.mul_mem_mul he he'
    have hu : ‖σ ((star z : 𝓞 L) : L)‖ = 1 :=
      le_antisymm (norm_ringOfIntegers_le σ (star z))
        (le_of_not_gt (mt (mem_placeOfEmb σ (star z)).mpr h))
    have hn : σ z * σ ((star z : 𝓞 L) : L) = (p : PadicAlgCl p) := by
      rw [← map_mul]
      change σ ((z * star z : 𝓞 L) : L) = _
      rw [hz]
      simp
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, ← hn, norm_mul, hu, mul_one]
  next he =>
    have hu : ‖σ z‖ = 1 :=
      le_antisymm (norm_ringOfIntegers_le σ z) (le_of_not_gt (mt (mem_placeOfEmb σ z).mpr he))
    simp [hu]

variable {I F : Type} [Fintype I] [NormedField F]

theorem norm_twist (h : I → ℤ) (s : I → Fˣ) (z : I → F)
    (hs : ∀ i, ‖(s i : F)‖ = ‖z i‖⁻¹) :
    ‖(↑(∏ i, s i ^ h i) : F)‖ = ‖∏ i, z i ^ (-h i)‖ := by
  change ‖(Units.coeHom F) (∏ i, s i ^ h i)‖ = _
  rw [map_prod, norm_prod, norm_prod]
  refine prod_congr rfl fun i _ => ?_
  change ‖(↑(s i ^ h i) : F)‖ = _
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, hs, norm_zpow, _root_.inv_zpow, _root_.zpow_neg]

end Terminal

namespace Arch.Restriction
variable {I n n' F : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [NormedField F] [IsUltrametricDist F]
    {d : Restriction I} {ι : n ⊕ Unit ≃ n'}
    {B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ}

theorem restriction_integral (he : d.Equivariant ι B)
    (g : I → GL n F) (s : I → Fˣ) (x : I → GL n' F)
    (hx : ∀ i, (x i).val = New.GL.blockScalar (fun _ : I => ι) (fun i => (g i).val)
      (fun i => (s i).val) i)
    (z : I → F) (hs : ∀ i, ‖(s i : F)‖ = ‖z i‖⁻¹)
    (v : WeylIndex n' d.input → F) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j, ‖(weylRep d.input d.twist x *ᵥ v) j‖ ≤ C)
    (i : WeylIndex n d.output) :
    ‖(weylRep d.output d.twist g *ᵥ
       ((∏ t, z t ^ ((d.m : ℤ) * d.H - d.singles t)) •
         (B.map (Int.cast : ℤ → F) *ᵥ v))) i‖ ≤ C := by
  have h := ultra_mulVec_le (B.map (Int.cast : ℤ → F)) _ zero_le_one hC
    (fun j k => IsUltrametricDist.norm_intCast_le_one F (B j k)) hv i
  have heq := Terminal.norm_twist (fun t => (d.singles t : ℤ) - d.m * d.H) s z hs
  simp only [neg_sub] at heq
  rw [mulVec_mulVec, he F g s x hx, Units.smul_def, smul_mulVec, Pi.smul_apply, norm_smul,
    heq, one_mul] at h
  rw [mulVec_smul, Pi.smul_apply, norm_smul, mulVec_mulVec]
  exact h

end Arch.Restriction
end Colmez
