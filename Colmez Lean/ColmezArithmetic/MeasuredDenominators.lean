import ColmezArithmetic.MeasuredDual

/-!
# The full axis and the two reciprocal denominators

The product of the denominator of the differential and the denominator
of its opposite is the full axis ideal. Locally the first test uses the
scalar dual and the second uses the order. Neither denominator requires
a globally principal full axis.
-/

noncomputable section
open NumberField New.Colmez Finset
open scoped Classical
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)

def dualDenom (M : Submodule (𝓞 L) (ι → L)) (i : ι) : Ideal (𝓞 L) :=
  Ideal.span {a : 𝓞 L | ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P, dualIntegralAt φ P ((a : L) • lifted τ F.m i)}

theorem dual_eq (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    dualDenom τ φ M i = differentialDenom M i := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (fun a ha => Ideal.subset_span ?_)
  · intro a ha
    apply mem_of_local
    intro P hp
    obtain ⟨G⟩ := local_frame hM hfg P hp
    exact (dual_local τ φ G hp.isPrime hM i a).mp (ha P hp G)
  · intro P hp G
    exact (dual_local τ φ G hp.isPrime hM i a).mpr
      ⟨1,hp.isPrime.one_notMem,by rwa [one_mul]⟩

variable [IsGalois ℚ K] [Fintype ι]

omit [Fintype ι] [DecidableEq ι] in
theorem full_ne_zero (ρ : E →ₐ[ℚ] K) : (fullIdeal ρ).map (integralLabel φ) ≠ 0 := by
  have hi : Function.Injective (fun ψ : E →ₐ[ℚ] K => φ.comp ψ) :=
    label_comp_injective Function.injective_id φ
  have hn := eigenProd_ne_bot (family_injective hi) ρ
  rw [fullIdeal,label_product _ _ (notMem_erase _ _)]
  exact (family_extension (fun ψ : E →ₐ[ℚ] K => ψ) φ ρ) ▸ hn

theorem dual_mul_opposite (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    dualDenom τ φ M i * oppositeDenom τ φ M i = (fullIdeal (τ i)).map (integralLabel φ) := by
  rw [dual_eq τ φ hM hfg,opposite_eq τ φ hτ hM hfg,full_factor τ φ hτ hM hfg]

theorem correction (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    idealLog ((projectedIdeal (Set.range τ) (τ i)).map (integralLabel φ)) -
      idealLog ((fullIdeal (τ i)).map (integralLabel φ)) =
    -idealLog (dualDenom τ φ M i) := by
  have hn := full_ne_zero φ (τ i)
  rw [full_factor τ φ hτ hM hfg i] at hn
  have h₁ := mt Ideal.absNorm_eq_zero_iff.mp (left_ne_zero_of_mul hn)
  have h₂ := mt Ideal.absNorm_eq_zero_iff.mp (right_ne_zero_of_mul hn)
  rw [dual_eq τ φ hM hfg,full_factor τ φ hτ hM hfg i]
  unfold idealLog
  rw [map_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr h₁) (Nat.cast_ne_zero.mpr h₂)]
  ring

end Colmez.Measured
