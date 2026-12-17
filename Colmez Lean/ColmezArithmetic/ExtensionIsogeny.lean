import ColmezArithmetic.PeriodAlignment

/-!
# Isogeny data from extension of complex multiplications

A single pair of complex exponentials with the full integral CM
action suffices. Their kernels can have different ideal classes.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

namespace CMExponential
variable (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

set_option maxHeartbeats 1200000 in
theorem ideal_of_extensions (hd : 2 * n = Module.finrank ℚ E)
    (h : U.ExtendDiagonal V) (k : V.ExtendDiagonal U) :
    ∃ (I : Ideal (𝓞 E)) (M : IdealMaps I A B), I ≠ ⊥ ∧
      IdealLift U V I (M.forward I.subtype) := by
  obtain ⟨v,w,hv,hw,I,hi,⟨D⟩⟩ := U.exists_alignment V hd
  obtain ⟨M,hm⟩ := D.maps hi (U.extend_forward V hv hw h) (U.extend_backward V hv hw k)
  let F := rescale hv hw
  refine ⟨I,M,hi,F,D.J,D.t,D.ne,D.injective,?_,?_,?_⟩
  · intro z
    have he := hm (F z)
    change U.u (F.symm (F z)) ≫ _ = V.u (F z) at he
    rw [F.symm_apply_apply] at he
    exact he.symm
  · intro z
    exact (D.source z).symm.trans (U.ker _)
  · ext z
    exact (V.ker z).symm.trans (D.target _)

theorem has_isogeny (hd : 2 * n = Module.finrank ℚ E)
    (h : U.ExtendDiagonal V) (k : V.ExtendDiagonal U) : Nonempty (IntegralIsogeny E A B) := by
  obtain ⟨_,M,hi,hl⟩ := U.ideal_of_extensions V hd h k
  exact ⟨M.of_lift U V hi hl⟩

end CMExponential
end Colmez
