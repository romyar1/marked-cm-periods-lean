import ColmezArithmetic.BostScalar
import New.Derivatives.Vacuum.HostSectionOfStage
import New.Derivatives.Vacuum.VacuumDescent

/-!
# A nonvanishing rank-one function on a fixed host field
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space New.stdLattice NumberField Real
open scoped Classical Pointwise

variable {E : Type} [Field E] [CMType E] [WeilData E]

abbrev Coordinates (E : Type) [Field E] [CMType E] := InfinitePlace E × Unit → ℂ

theorem even_semichar {y : Unit → E} (hy : y ∈ idealLattice E Unit) :
    semichar (finiteImage ((2 : E) • y)) = 1 := by
  have hs : semichar (finiteImage y) * semichar (finiteImage y) = 1 := by
    simpa [semichar_neg,ratRiemannForm,realImage_neg,semichar_eq_one_of_dotProduct_self_eq_zero]
      using (semichar_finiteImage_add hy (neg_mem hy)).symm
  rw [two_smul E y,semichar_finiteImage_add hy hy,hs]
  simp [ratRiemannForm]

/-- A rank-one theta function translated to be nonzero at the origin.
The even displacement removes its finite semicharacter. -/
structure Host (E : Type) [Field E] [CMType E] [WeilData E] (H : ℝ) where
  G : Coordinates E → ℂ
  analytic : Differentiable ℂ G
  nonzero : G 0 ≠ 0
  periods : ∀ y ∈ idealLattice E Unit, ratShift ((2 : E) • y) G = G
  integral : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : Unit → E),
    ‖ιₚ (ratShift y G 0)‖ ≤ 1
  bounded : ∀ (ρ : ℂ ≃+* ℂ) (y : Unit → E), ‖ρ (ratShift y G 0)‖ ≤ exp H

theorem host_of_scale {H : ℝ} (hb : BoundedScale E H) : Nonempty (Host E H) := by
  obtain ⟨b,hb,hi,ha⟩ := hb
  let V := stdSpace E Unit
  let F := entireTheta (b • V.vacElem)
  have ht : IsThetaFunction (idealLattice E Unit) F := by
    rw [show F = b • entireTheta V.vacElem by
      unfold F; rw [← entireThetaHom_apply,map_smul,entireThetaHom_apply]]
    exact V.isThetaFunction_iff.mpr ⟨b,rfl⟩
  have h₀ : F ≠ 0 := by
    unfold F
    rw [← entireThetaHom_apply,map_smul,entireThetaHom_apply]
    exact smul_ne_zero hb V.entireTheta_vacElem_ne_zero
  obtain ⟨t,ht',hn⟩ := ERH.VacuumDescent.exists_twoTorsion_ratShift_ne_zero h₀ ht
  have hp (y : Unit → E) : ∃ (ζ : ℂ) (x : Unit → 𝔸f E), IsOfFinOrder ζ ∧
      ratShift y (ratShift t F) 0 = ζ * vacuumAt E b x := by
    obtain ⟨x,hx⟩ := (V.range_apply_finVec_eq_range_ratShift_entireTheta
      (V.finitePart.smul_mem b V.vacElem_mem_finitePart)).symm.subset ⟨y+t,rfl⟩
    refine ⟨Complex.exp (π * Complex.I * ratRiemannForm y t),x,?_,?_⟩
    · rw [exp_ratRiemannForm]
      exact isOfFinOrder_ψf _
    · have hx' : vacuumAt E b x = ratShift (y+t) F 0 := by
        simpa only [F,V,Space.smul_apply,smul_eq_mul,vacuumAt] using hx
      rw [ratShift_ratShift,hx']
      rfl
  refine ⟨⟨ratShift t F,differentiable_thetaShift _ _ ht.differentiable,hn,?_,?_,?_⟩⟩
  · intro y hy
    have hs := New.signedShift_two_smul_ratShift ht ht' hy
    rwa [signedShift_apply,even_semichar hy,one_smul] at hs
  · intro p _ _ y
    obtain ⟨ζ,x,hζ,he⟩ := hp y
    have hz : ‖ιₚ ζ‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hζ).norm_eq_one
    rw [he,map_mul,norm_mul,hz,one_mul]
    exact hi p x
  · intro ρ y
    obtain ⟨ζ,x,hζ,he⟩ := hp y
    have hz : ‖ρ ζ‖ = 1 := ((ρ : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [he,map_mul,norm_mul,hz,one_mul]
    exact ha ρ x

end Colmez.Vacuum
