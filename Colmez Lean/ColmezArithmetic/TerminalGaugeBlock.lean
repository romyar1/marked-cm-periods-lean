import ColmezArithmetic.TerminalBlockPoint

/-!
# The conjugate generator in the adapted gauge

The weight is evaluated at the conjugate of the chosen complex
embedding. Thus the condition that z vanish in the weight residue
field is exactly the condition that its conjugate vanish at the
original embedding.
-/
noncomputable section
open New New.Gf New.Space New.IsSplitLevel NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal

variable {E n m R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype R] [DecidableEq R]
    {N : ℕ} [hp : Fact N.Prime] (ι : ℂ ≃+* PadicAlgCl N)
    [Λ : IsSplitLevel (weightPlaces E ι) N] (i : m ⊕ Unit ≃ R) (e : n ⊕ Unit ≃ R)
    (he : i (.inr ()) = e (.inr ())) {z : 𝓞 E} (hz : z * star z = N)

local notation "Pₜ" => weightPlaces E ι
local notation "bₜ" => basis (P := Pₜ) i (RankScalar.places N z)
local notation "tₜ" => fun j => lastUnit (ι.toRingHom.comp (New.Φ j)) (star z)

include he hz in
omit [Fintype n] [DecidableEq n] in
set_option maxHeartbeats 700000 in
theorem inverse_marked (τ : InfinitePlace E) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ)) (bₜ)⁻¹.val =
      GeneralLinearGroup.map (algebraMap (PadicAlgCl N) ℂ_[N]) (oneBlock e tₜ τ) := by
  rw [Subgroup.coe_inv, map_inv, map_basis]
  have hd (f : R → ℂ_[N]ˣ) : (diagGL f)⁻¹ = diagGL f⁻¹ := (map_inv diagGL f).symm
  rw [hd]
  simp only [weight_place, RankScalar.places_iff hp.out hz, mem_star_place, he, oneBlock, lastUnit]
  apply Units.ext
  refine Matrix.ext fun r s => ?_
  rw [coe_diagGL]
  change _ = algebraMap (PadicAlgCl N) ℂ_[N] ((diagGL _).val r s)
  rw [coe_diagGL, diagonal_apply, diagonal_apply, Pi.inv_apply]
  split_ifs <;> simp_all only [Units.val_inv_eq_inv_val, Units.val_one, Units.val_mk0,
    map_zero, map_one, map_inv₀, map_natCast, inv_one] <;> grind

variable [PadicPlace N] (hι : ιₚ = complexToCp ι) {κ : InfinitePlace E → ℕ → ℕ}
    (c : InfinitePlace E → ℤ) (g : Gf E n) (v : WeylIndex R κ → ℂ)

include he hz hι in
set_option maxHeartbeats 950000 in
theorem block_gauge (hg : g ∈ integralAbove n N)
    (hv : weylGauge κ c (insertBlock e g * bₜ) v ≤ 1) :
    ∀ j, ‖(weylRep κ c (oneBlock e tₜ) *ᵥ (ι ∘ v)) j‖ ≤ 1 := by
  have hs (τ : InfinitePlace E) :
      let φ := adeleExtension (weightEmbedding ιₚ τ)
      GeneralLinearGroup.map φ (insertBlock e g * bₜ)⁻¹.val =
        GeneralLinearGroup.map φ (bₜ * insertBlock e g)⁻¹.val := by
    dsimp only
    rw [hι, Subgroup.coe_inv, Subgroup.coe_inv, map_inv, map_inv, Subgroup.coe_mul,
      Subgroup.coe_mul, map_mul, map_mul, map_basis, he]
    apply congrArg Inv.inv
    by_cases hw : placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ RankScalar.places N z
    · simp only [hw, and_true]
      exact (insert_diagonal e _ g _).eq
    · simp only [hw, and_false, ↓reduceIte]
      simpa using (insert_diagonal e (adeleExtension (weightEmbedding (complexToCp ι) τ)) g 1).eq
  rw [show weylGauge κ c (insertBlock e g * bₜ) v = weylGauge κ c (bₜ * insertBlock e g) v from
    congrArg (fun X => ‖weylRep κ c X *ᵥ (ιₚ ∘ v)‖) (funext hs)] at hv
  rw [weylGauge_mul_of_mem_integralAbove _ (insert_integral e hg)] at hv
  simp only [weylGauge, hι, inverse_marked ι i e he hz, weylRep_map] at hv
  intro j
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp hv j
  rw [← PadicComplex.norm_extends N]
  change ‖algebraMap (PadicAlgCl N) ℂ_[N] ((weylRep κ c (oneBlock e tₜ) *ᵥ (ι ∘ v)) j)‖ ≤ 1
  simp only [mulVec, dotProduct, complexToCp, Matrix.map_apply, Function.comp_apply,
    RingHom.comp_apply, map_sum, map_mul] at h ⊢
  exact h

end Colmez.Terminal
