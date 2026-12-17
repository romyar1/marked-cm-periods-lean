import ColmezArithmetic.GoodThetaPull
import ColmezArithmetic.SeparationWeilPeriods
import ColmezArithmetic.SeparationRefineMultiplier
import New.Derivatives.Vacuum.MarkedTranslationLift

/-!
# Translation at a cleared rational address on the marked CM torus
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety New.Space New.WeilData Colmez.Vacuum CategoryTheory AlgebraicGeometry
open NumberField CommRingCat Complex Colmez.Vacuum.IntegralSection.Chart
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped Classical ComplexConjugate

variable {E O : Type} [Field E] [CMType E] [WeilData E] [CommRing O] [ValuativeArc O]
    {A : Over (Spec (of O))} [AddObj A] [ModuleObj (𝓞 E) A] {I : Type} {L : LineBundle A.left I}
    (u : TorusSpace E →+ (𝟙_ (Over (Spec (of O))) ⟶ A)) (F : AnalyticFrame (atGeneric u) L)
    (hker : ∀ l ∈ realLattice E Unit, u l = 0)
    (ha : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hol : ∀ z, HolomorphicAt (atGeneric u) z)
    (β : 𝓞 E)
    (hr : ∀ x y : A ⟶ A, L.picClass.pairing (β • x) y = L.picClass.pairing x (star β • y))
    (hβ : ∀ z, atGeneric u z ≫ (β • 𝟙 A).left = atGeneric u (diagonal β z))

theorem cleared_address {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit) :
    ∃ a : TorusSpace E, n • a ∈ realLattice E Unit ∧ diagonal β a = realImage γ := by
  have he' : ((star β : 𝓞 E) : E) * (β : E) = n := by exact_mod_cast he
  have hb : (β : E) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he'
    exact hn (by exact_mod_cast he'.symm)
  refine ⟨realImage ((β : E)⁻¹ • γ),?_,?_⟩
  · refine mem_realLattice.mpr ⟨(star β : E) • γ,hγ,?_⟩
    change realImageHom ((star β : E) • γ) = n • realImageHom ((β : E)⁻¹ • γ)
    rw [← map_nsmul]
    apply congrArg realImageHom
    ext j
    change (star β : E) * γ j = n • ((β : E)⁻¹ * γ j)
    rw [nsmul_eq_mul,← he']
    field_simp
    exact mul_comm _ _
  · rw [← WeilComparison.diagonal_real,smul_inv_smul₀ hb]

theorem signed_finite (l : TorusSpace E) (hl : l ∈ realLattice E Unit) :
    IsOfFinOrder (signedFactor E l) :=
  isOfFinOrder_canonicalMultiplier_of_mem_realLattice (fun _ _ => rfl) hl

include hol hker ha hr hβ in
theorem translated_cm {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit) (s : L.H0 O) :
    ∃ r : (L.pull (β • 𝟙 A).left).H0 O,
      ∀ z i j, LandsIn (atGeneric u (diagonal β z)) (L.opens i) →
        LandsIn (atGeneric u (diagonal β z + realImage γ)) (L.opens j) →
        F.value (diagonal β z) i * r.val i (of ℂ) (atGeneric u z) =
          exp (-(fockForm _ (realImage γ) (diagonal β z) +
              fockForm _ (realImage γ) (realImage γ) / 2)) *
            (F.value (diagonal β z + realImage γ) j *
              s.val j (of ℂ) (atGeneric u (diagonal β z + realImage γ))) := by
  obtain ⟨a,hp,heq⟩ := cleared_address β hn he γ hγ
  have h := translated_pull u F a hker ha Refinement.signed_appell hol β (star β) hr
    (diagonal β) hβ (fun _ hl => diagonal_lattice β hl) hn he hp signed_finite s
  rw [heq] at h
  exact h


end Colmez.Local.ThetaLift
