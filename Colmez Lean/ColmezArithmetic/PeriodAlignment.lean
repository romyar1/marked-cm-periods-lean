import ColmezArithmetic.DiagonalExtension
import SharedLean.CM.PeriodInclusion

/-!
# From the two complex exponential maps to an ideal inclusion

The index calculation uses only one embedding of the field of
definition. Both lattices are identified with ideals using the
integral action on the given exponential maps.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped nonZeroDivisors
namespace Colmez
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

namespace CMExponential
variable (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')
local notation "τ" => fun i => σ.toRatAlgHom.comp (e i)

include U in
theorem stable : StablePeriods (fun i => σ.toRatAlgHom.comp (e i)) Λ := by
  intro a z hz
  apply (U.ker _).mp
  change U.points.u (cmMul e σ a z) = 0
  rw [U.points.action]
  exact (congrArg (fun x => a • x) ((U.ker _).mpr hz)).trans (smul_zero _)

variable {v w : Fin n → ℂ} {I : Ideal (𝓞 E)} {J : FractionalIdeal (𝓞 E)⁰ E}

set_option maxHeartbeats 900000 in
def alignment (hj : J ≠ 0) (hw0 : w ≠ 0)
    (hv : PeriodBasis (τ) Λ v ((I : FractionalIdeal (𝓞 E)⁰ E) * J))
    (hw : PeriodBasis (τ) Λ' w J) :
    (U.scaled hv.1 hw.1).Alignment V.points I where
  J := J
  ne := hj
  t := periodMap (τ) w
  injective := periodMap_injective _ hw0
  equivariant c z := by
    ext i
    change σ (e i (c * z)) * w i = σ (e i c) * (σ (e i z) * w i)
    rw [map_mul,map_mul,mul_assoc]
  source z := by
    let F := rescale hv.1 hw.1
    have he (a : E) : F (periodMap (τ) v a) = periodMap (τ) w a := by
      ext i
      change w i / v i * (σ (e i a) * v i) = σ (e i a) * w i
      have hn := hv.1 i
      field_simp
    change U.u (F.symm z) = 0 ↔ _
    rw [U.ker,hv.2]
    constructor
    · rintro ⟨a,ha,ha'⟩
      exact ⟨a,ha,(he a).symm.trans (F.eq_symm_apply.mp ha')⟩
    · rintro ⟨a,ha,ha'⟩
      exact ⟨a,ha,F.eq_symm_apply.mpr ((he a).trans ha')⟩
  target z := (V.ker z).trans (hw.2 z)

set_option maxHeartbeats 1200000 in
theorem exists_alignment (hd : 2 * n = Module.finrank ℚ E) :
    ∃ (v w : Fin n → ℂ) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
      (I : Ideal (𝓞 E)), I ≠ ⊥ ∧ Nonempty ((U.scaled hv hw).Alignment V.points I) := by
  let := U.lattice
  let := V.lattice
  have hd' : 2 * Fintype.card (Fin n) = Module.finrank ℚ E := by rwa [Fintype.card_fin]
  obtain ⟨v,w,I,J,hi,hj,hv,hw⟩ := U.stable.inclusion V.stable hd'
  have hp := Module.finrank_pos (R := ℚ) (M := E)
  have hw0 : w ≠ 0 := fun he => hw.1 ⟨0,by omega⟩ (congrFun he _)
  exact ⟨v,w,hv.1,hw.1,I,hi,⟨U.alignment V hj hw0 hv hw⟩⟩

end CMExponential
end Colmez
