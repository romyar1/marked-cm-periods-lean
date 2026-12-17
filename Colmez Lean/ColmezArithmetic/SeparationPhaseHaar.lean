import ColmezArithmetic.SeparationIntegralFrame

/-!
# Haar norm comparison on reindexed period lattices

The Gaussian is the value of the Appell–Humbert shift at the origin.
Periodicity of its norm and functoriality of the Haar probability
measure compare two signed readings under an isometric reindexing.
-/
noncomputable section
open New New.Variety New.Arakelov New.Space New.RealComplexForm NumberField CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E F L : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ τ : L →+* ℂ} (C : H.Chart σ E) (D : H.Chart τ F)

theorem norm_periodic (h : C.Signed) :
    IsContPeriodic (realLattice E Unit).toAddSubgroup (fun z =>
      ((‖C.read H.S z * Fock.realVac z‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨χ,ha,hf⟩ := C.signed_type h
  have he (z : TorusSpace E) : C.read H.S z * Fock.realVac z =
      (fockForm _).thetaShift z (C.read H.S) 0 := by
    rw [thetaShift_apply_apply,map_zero,zero_add,zero_add,← neg_div,mul_comm]
    rfl
  simp only [he]
  refine ⟨?_,fun l hl z => ?_⟩
  · have hc := h.1.differentiable.continuous
    simp only [thetaShift_apply_apply]
    fun_prop
  have hu : ‖Complex.exp (-((Real.pi : ℂ) * Complex.I * (fockForm _).riemannForm z l)) * χ l‖ = 1 := by
    simp [Complex.norm_exp,ha.norm_eq_one l hl]
  dsimp only
  rw [add_comm l z,ha.thetaShift_add_eq_smul_of_mem hf z hl,Pi.smul_apply,smul_eq_mul,
    norm_mul,hu,one_mul]

theorem same_norm (h : D.Signed) (e : TorusSpace E ≃L[ℂ] TorusSpace F)
    (hl : ∀ l ∈ realLattice E Unit, e l ∈ realLattice F Unit)
    (hf : ∀ z w, fockForm _ (e z) (e w) = fockForm _ z w)
    (he : ∀ z, C.read H.S z = D.read H.S (e z)) :
    torusNormSq E (C.read H.S) = torusNormSq F (D.read H.S) := by
  have hv (z : TorusSpace E) : Fock.realVac (e z) = Fock.realVac z := by
    change Complex.exp (-(fockForm _ (e z) (e z)) / 2) = Complex.exp (-(fockForm _ z z) / 2)
    rw [hf]
  have hm := quotMean_comp (realLattice E Unit).toAddSubgroup e.toLinearEquiv.toAddMonoidHom
    (D.norm_periodic h) hl e.surjective e.continuous
  unfold torusNormSq
  rw [← hm]
  apply congrArg Complex.re
  apply congrArg (quotMean _)
  funext z
  change _ = ((‖D.read H.S (e z) * Fock.realVac (e z)‖ ^ 2 : ℝ) : ℂ)
  rw [hv,he]

end Colmez.Vacuum.IntegralSection.Chart
