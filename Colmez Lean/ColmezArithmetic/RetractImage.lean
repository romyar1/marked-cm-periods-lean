import ColmezArithmetic.RetractSplit
import SharedLean.CM.PeriodSplitting

/-!
# Exact image and retraction on the scheme

The endomorphism is tested on the large exponential. Commuting
with the diagonal action only uses the common character of a block.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {m n : ℕ} {e : Fin m → E →ₐ[ℚ] L} {r : Fin n → Fin m} {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (U : CMExponential A (e ∘ r) σ Λ) (P : PeriodSummand r Δ Λ)

set_option maxHeartbeats 1900000 in
theorem split_summand {ε : A ⟶ A} (he : IsAdditive ε)
    (action : ∀ z, U.u z ≫ ε = U.u (P.f (P.g z))) :
    ∃ (X : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
      (ι : X ⟶ A) (ρ : A ⟶ X), IsLinear (R := 𝓞 E) ι ∧ IsLinear (R := 𝓞 E) ρ ∧
      ι ≫ ρ = 𝟙 X ∧ ∀ z, U.u z ≫ (ρ ≫ ι) = U.u (P.f (P.g z)) := by
  refine U.splitting he (P.f.comp P.g) ?_ ?_ action
  · intro z
    exact congrArg P.f (P.retract (P.g z))
  · intro a z
    let d := fun i => σ (e i a)
    change P.f (P.g ((d ∘ r) * z)) = (d ∘ r) * P.f (P.g z)
    rw [P.reverse,P.forward]

end Colmez.CMExponential
