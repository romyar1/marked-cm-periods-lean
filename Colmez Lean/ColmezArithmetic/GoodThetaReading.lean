import ColmezArithmetic.GoodThetaCM

/-!
# Normalized translation of an integral theta reading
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

set_option maxHeartbeats 350000 in
include hol hker ha hr hβ in
theorem translate_reading {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit) (s : L.H0 O)
    (k : TorusSpace E → ℂ)
    (hk : ∀ z, ∃ j, LandsIn (atGeneric u z) (L.opens j) ∧
      k z = F.value z j * s.val j (of ℂ) (atGeneric u z)) :
    ∃ r : (L.pull (β • 𝟙 A).left).H0 O,
      ∀ z i, LandsIn (atGeneric u (diagonal β z)) (L.opens i) →
        F.value (diagonal β z) i * r.val i (of ℂ) (atGeneric u z) = ratShift γ k (diagonal β z) := by
  obtain ⟨r,hr'⟩ := translated_cm u F hker ha hol β hr hβ hn he γ hγ s
  refine ⟨r,fun z i hi => ?_⟩
  obtain ⟨j,hj,hk'⟩ := hk (diagonal β z + realImage γ)
  change _ = exp (-(fockForm _ (realImage γ) (diagonal β z) +
    fockForm _ (realImage γ) (realImage γ) / 2)) * k (diagonal β z + realImage γ)
  rw [hk']
  exact hr' z i j hi hj


end Colmez.Local.ThetaLift
