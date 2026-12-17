import ColmezArithmetic.SeparationVacuumRoots

/-!
# One similitude and a nonvanishing fourth-power section

The two comparisons of sections can have unrelated complex
scalars. Their values at the origin determine those scalars, and
the quotient of the regular coordinates determines the comparison
of the fourth powers of the rigidified frames.
-/

noncomputable section
open New MvPowerSeries NumberField
open scoped Classical
namespace Colmez.Vacuum

variable {I : Type} {P Q F G : MvPowerSeries I ℂ} {q : I → ℂ} {N : ℕ}

private theorem quotient_frame (σ : ℂ →+* ℂ) (h : Separating q N) (hq : ∀ i, q i ∈ algebraics)
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1)
    (hp : P.constantCoeff ≠ 0) (hP : DefinedOver algebraics P) (hQ : DefinedOver algebraics Q)
    {a b : ℂ}
    (hs : rescale q (P * F) = C a * (Q * F ^ N))
    (ht : rescale (σ ∘ q) (P.map σ * G) = C b * (Q.map σ * G ^ N)) :
    DefinedOver algebraics F ∧ F.map σ = G := by
  have ha : P.constantCoeff = a * Q.constantCoeff := by
    simpa [rescale_constant,hf] using congrArg constantCoeff hs
  have hb : σ P.constantCoeff = b * σ Q.constantCoeff := by
    simpa [rescale_constant,hg] using congrArg constantCoeff ht
  have hQ0 : Q.constantCoeff ≠ 0 := (mul_ne_zero_iff.mp (ha ▸ hp)).2
  have hb' : b = σ a := mul_right_cancel₀ ((map_ne_zero σ).mpr hQ0)
    (hb.symm.trans (by rw [ha,map_mul]))
  have ha' : a ∈ algebraics := by
    have he : a = P.constantCoeff / Q.constantCoeff := (eq_div_iff hQ0).mpr ha.symm
    rw [he, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    exact algebraics.div_mem (hP _) (hQ _)
  let V := rescale q P
  have hv : V.constantCoeff ≠ 0 := by rwa [show V = _ from rfl,rescale_constant]
  let U := V⁻¹ * (C a * Q)
  have hu : U.constantCoeff = 1 := by
    simp only [U,map_mul,constantCoeff_inv,constantCoeff_C,← ha]
    rw [show V = _ from rfl,rescale_constant,inv_mul_cancel₀ hp]
  have hU : DefinedOver algebraics U :=
    ((hP.rescaled hq).inverse hv).mul ((DefinedOver.const ha').mul hQ)
  have hs' : rescale q F = U * F ^ N := by
    rw [map_mul] at hs
    rw [show U = _ from rfl,mul_assoc,mul_assoc,← hs,← mul_assoc,
      MvPowerSeries.inv_mul_cancel _ hv,one_mul]
  have hv' : rescale (σ ∘ q) (P.map σ) = V.map σ := by
    ext d
    simp [V,coeff_rescale,Finsupp.prod]
  have ht' : rescale (σ ∘ q) G = U.map σ * G ^ N := by
    rw [map_mul,hv',hb'] at ht
    rw [show U = _ from rfl,map_mul,map_mul,map_C,mul_assoc,mul_assoc,← ht,
      ← mul_assoc,← map_mul,MvPowerSeries.inv_mul_cancel _ hv,map_one,one_mul]
  exact ⟨frame_descent h hq hf hu hU hs',frame_transport σ h hf hg hu hs' ht'⟩

variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem FrameLaw.of_section (ρ : ℂ ≃+* ℂ) (A : Similitude E) {P Q F G : Series E}
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1)
    (hp : P.constantCoeff ≠ 0) (hP : DefinedOver algebraics P) (hQ : DefinedOver algebraics Q)
    {a b : ℂ}
    (hs : rescale A.eigen (P * F ^ 4) = C a * (Q * F ^ ((2*A.b)^2)))
    (ht : rescale (ρ ∘ A.eigen) (P.map (ρ : ℂ →+* ℂ) * G ^ 4) =
      C b * (Q.map (ρ : ℂ →+* ℂ) * G ^ ((2*A.b)^2))) : FrameLaw ρ F G := by
  have hF : (F ^ 4).constantCoeff = 1 := by simp [hf]
  have hG : (G ^ 4).constantCoeff = 1 := by simp [hg]
  rw [show (2*A.b)^2 = 4 * A.b^2 by ring, pow_mul] at hs ht
  obtain ⟨ha,he⟩ := quotient_frame (ρ : ℂ →+* ℂ) A.separating A.algebraic hF hG hp hP hQ hs ht
  rw [map_pow] at he
  exact FrameLaw.of_descended ρ hf (root_descent (by decide : 4 ≠ 0) hf ha)
    (root_unique (by decide : 4 ≠ 0) (by simp [hf]) hg he)

end Colmez.Vacuum
