import ColmezArithmetic.GoodDualChart
import ColmezArithmetic.GoodJacobianPairing
import ColmezArithmetic.GoodFrameTransfer

/-!
# The residual cotangent comparison from an integral tangent chart
-/

noncomputable section
namespace Colmez.Local.Good

open New New.Colmez NumberField Module SharedLean.CM IsLocalRing
open scoped Matrix Classical
attribute [local instance] Ideal.Quotient.field

variable {E L I T U : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Fintype T] [Fintype I] {p : ℕ} [Fact p.Prime]

/-- In a smooth chart of the integral model the Jacobian carries
the embedded Lie lattice to integral tangent coordinates. Reducing
these coordinates exhibits the extension of the residue field. -/
def JacobianComparison (M : Submodule (𝓞 L) (U → L))
    (P : Ideal (𝓞 L)) [P.IsMaximal] (χ : 𝓞 L ⧸ P →+* ResidueField (valRingCp p))
    (J : Matrix T I ℂ_[p]) (x : M → I → ℂ_[p]) : Prop :=
  letI := χ.toAlgebra
  ∃ g : (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) →ₗ[𝓞 L ⧸ P] (T → ResidueField (valRingCp p)),
    IsBaseChange (ResidueField (valRingCp p)) g ∧
    ∀ m : M, ∃ u : T → valRingCp p,
      (∀ t, (u t : ℂ_[p]) = (J *ᵥ x m) t) ∧ specialVector u = g (Submodule.Quotient.mk m)

variable [DecidableEq U] {τ : U → E →ₐ[ℚ] L} {M : Submodule (𝓞 L) (U → L)}
    (F : CyclicFrame τ M) {P : Ideal (𝓞 L)} [P.IsMaximal]
    {χ : 𝓞 L ⧸ P →+* ResidueField (valRingCp p)}
    {J : Matrix T I ℂ_[p]} {α : 𝓞 E → I → ℂ_[p]} {x : M → I → ℂ_[p]}

set_option maxHeartbeats 500000 in
theorem frameComparison_of_jacobian (hfg : M.FG)
    (H : JacobianComparison M P χ J x)
    (hx : ∀ a m, x (latticeAction (fun i => integralLabel (τ i)) M F.stable a m) = α a * x m) :
    FrameComparison F χ J α := by
  let := χ.toAlgebra
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ P) _
  obtain ⟨g,hg,hj⟩ := H
  obtain ⟨f,hf,hc⟩ := dual_chart g hg
  refine ⟨f,hf,fun a ξ c d he hd => ?_⟩
  apply (hc _ _).mpr
  intro v
  obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  let m' := latticeAction (fun i => integralLabel (τ i)) M F.stable a m
  obtain ⟨u,hu,hu'⟩ := hj m
  obtain ⟨w,hw,hw'⟩ := hj m'
  have h := (hc ξ (specialVector c)).mp he (Submodule.Quotient.mk m')
  rw [← hw'] at h
  rw [← hu']
  exact (reduction_pair hu hw (hx a m) hd).trans h

end Colmez.Local.Good
