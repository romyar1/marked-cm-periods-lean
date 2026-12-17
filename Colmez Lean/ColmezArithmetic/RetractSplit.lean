import ColmezArithmetic.SeparationIntegralDensity
import ColmezArithmetic.DiagonalPeriods
import New.Derivatives.Vacuum.IdempotentKernel

/-!
# Splitting an integral endomorphism detected on one complex fibre

Density detects idempotence and commutation with the CM action.
The kernel construction of Axiom Math then gives a split abelian
scheme over the whole number ring.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {n : ℕ} {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ Λ)

theorem separating_family : IsSeparatingFamily (fun z => (U.u z).left) := by
  let f := σ.comp (algebraMap (𝓞 L) L)
  have hi : Function.Injective f := σ.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hb : IsDenseFamily (fun _ : Unit => complexBase σ) := by
    have hd : DenseRange (complexBase σ) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (by change RingHom.ker f ≤ _; rw [(RingHom.injective_iff_ker_eq_bot f).1 hi]; exact bot_le)
    apply Dense.mono _ hd
    rintro _ ⟨t,rfl⟩
    exact ⟨(),congrArg (complexBase σ) (Subsingleton.elim _ _)⟩
  refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom,
    hb.of_fibres A.hom fun _ y hy => ?_⟩
  obtain ⟨z,hz⟩ := U.surj (Over.homMk y hy)
  exact ⟨z,congrArg CommaMorphism.left hz⟩

theorem hom_ext {f g : A ⟶ A} (h : ∀ z, U.u z ≫ f = U.u z ≫ g) : f = g :=
  IsSeparatingFamily.hom_ext (η := fun _ => complexBase σ) (e := U.u) U.separating_family h

theorem diagonal_action (a : 𝓞 E) (z : Fin n → ℂ) :
    U.u ((fun i => σ (e i a)) * z) = a • U.u z := by
  rw [← U.action]
  exact congrArg U.u (funext fun i => (Matrix.mulVec_diagonal (fun k => σ (e k a)) z i).symm)

set_option maxHeartbeats 1600000 in
theorem splitting {ε : A ⟶ A} (he : IsAdditive ε) (p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hp : ∀ z, p (p z) = p z)
    (comm : ∀ (a : 𝓞 E) z, p ((fun i => σ (e i a)) * z) = (fun i => σ (e i a)) * p z)
    (action : ∀ z, U.u z ≫ ε = U.u (p z)) :
    ∃ (X : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
      (ι : X ⟶ A) (ρ : A ⟶ X), IsLinear (R := 𝓞 E) ι ∧ IsLinear (R := 𝓞 E) ρ ∧
      ι ≫ ρ = 𝟙 X ∧ ∀ z, U.u z ≫ (ρ ≫ ι) = U.u (p z) := by
  have hid : ε ≫ ε = ε := U.hom_ext fun z => by rw [← Category.assoc,action,action,hp]
  have hl : IsLinear (R := 𝓞 E) ε := by
    refine { he with smul_id_comp := ?_ }
    intro a
    apply U.hom_ext
    intro z
    rw [← Category.assoc,ModuleObj.comp_smul,Category.comp_id,ModuleObj.comp_smul,
      ← U.diagonal_action,action,comm,U.diagonal_action,action]
  obtain ⟨X,hX,mX,ι,ρ,_,hi,hr,hp',h⟩ := exists_idempotentKernel_linear (R := 𝓞 E) ε hid
  exact ⟨X,hX,mX,ι,ρ,hi,hr,h,fun z => by rw [hp',action]⟩

end Colmez.CMExponential
