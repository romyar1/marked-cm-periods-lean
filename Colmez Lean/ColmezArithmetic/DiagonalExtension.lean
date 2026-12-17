import ColmezArithmetic.IdealAlignment

/-!
# Extending diagonal maps between two CM tori

The extension property concerns complex linear maps preserving the
two period lattices. It is independent of the coordinates used to
represent the source lattice as a subideal of the target.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez
variable {n : ℕ} {v w : Fin n → ℂ}

def rescale (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z i => w i / v i * z i
      invFun := fun z i => v i / w i * z i
      left_inv := by
        intro z
        ext i
        dsimp
        field_simp [hv i,hw i]
      right_inv := by
        intro z
        ext i
        dsimp
        field_simp [hv i,hw i]
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

namespace CMExponential
variable (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

def ExtendDiagonal : Prop :=
  ∀ d : Fin n → ℂ, (∀ z ∈ Λ, d * z ∈ Λ') →
    ∃ f : A ⟶ B, IsAdditive f ∧ ∀ z, U.u z ≫ f = V.u (d * z)

variable (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)

def scaled : CMPoints A e σ where
  u z := U.u ((rescale hv hw).symm z)
  onto := U.surj.comp (rescale hv hw).symm.surjective
  action a z := by
    have he : (rescale hv hw).symm (cmMul e σ a z) =
        cmMul e σ a ((rescale hv hw).symm z) := by
      ext i
      exact mul_left_comm _ _ _
    rw [he]
    exact U.points.action _ _

theorem extend_forward (h : U.ExtendDiagonal V) :
    (U.scaled hv hw).Extensions V.points := by
  intro c hc
  let F := rescale hv hw
  let d := fun i => σ (e i c) * (w i / v i)
  have he (z) : d * z = cmMul e σ c (F z) := funext fun _ => mul_assoc _ _ _
  have hl (z) (hz : z ∈ Λ) : d * z ∈ Λ' := by
    rw [he,← V.ker]
    apply hc
    change U.u (F.symm (F z)) = 0
    rw [F.symm_apply_apply]
    exact (U.ker z).mpr hz
  obtain ⟨f,hf,hg⟩ := h d hl
  refine ⟨f,hf,fun z => ?_⟩
  change U.u (F.symm z) ≫ f = V.u (cmMul e σ c z)
  rw [hg,he,F.apply_symm_apply]

theorem extend_backward (h : V.ExtendDiagonal U) :
    V.points.Extensions (U.scaled hv hw) := by
  intro c hc
  let F := rescale hv hw
  let d := fun i => v i / w i * σ (e i c)
  have he (z) : d * z = F.symm (cmMul e σ c z) := funext fun _ => mul_assoc _ _ _
  have hl (z) (hz : z ∈ Λ') : d * z ∈ Λ := by
    rw [he,← U.ker]
    exact hc _ ((V.ker z).mpr hz)
  obtain ⟨f,hf,hg⟩ := h d hl
  refine ⟨f,hf,fun z => ?_⟩
  change V.u z ≫ f = U.u (F.symm (cmMul e σ c z))
  rw [hg,he]

end CMExponential
end Colmez
