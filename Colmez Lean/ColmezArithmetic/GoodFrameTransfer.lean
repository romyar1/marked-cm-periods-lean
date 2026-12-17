import ColmezArithmetic.GoodFrameCyclic
import ColmezArithmetic.GoodFibreOrbit
import ColmezArithmetic.GoodDifferentialAction
import ColmezArithmetic.GoodLocalMap

/-!
# Comparison of global cotangents with the local smooth chart
-/

noncomputable section
namespace Colmez.Local.Good

open New New.Colmez NumberField Module SharedLean.CM IsLocalRing Ordinary Tate.FormalInverse
open scoped Classical
attribute [local instance] Ideal.Quotient.field

variable {E L I T U : Type} [DecidableEq U] [Field E] [NumberField E] [Field L] [NumberField L] [Fintype T] {p : ℕ} [Fact p.Prime]
    {τ : U → E →ₐ[ℚ] L} {M : Submodule (𝓞 L) (U → L)} (F : CyclicFrame τ M)
    {P : Ideal (𝓞 L)} [P.IsMaximal] (χ : 𝓞 L ⧸ P →+* ResidueField (valRingCp p))
    (J : Matrix T I ℂ_[p]) (α : 𝓞 E → I → ℂ_[p])

/-- At a given place of the model field, extension of the global
cotangent fibre spans the local smooth cotangent and respects the
action of CM integers. It suffices to compare the special fibres. -/
def FrameComparison : Prop :=
  ∃ f : Dual (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) →ₛₗ[χ]
      (T → ResidueField (valRingCp p)),
    Submodule.span (ResidueField (valRingCp p)) (Set.range f) = ⊤ ∧
    ∀ a ξ c d, specialVector c = f ξ → differential J d = α a * differential J c →
      specialVector d = f (ξ ∘ₗ quotAction (fun i => integralLabel (τ i)) M F.stable P a)

theorem cyclicDifferential_of_frame
    [Fintype I] [DecidableEq I] (hfg : M.FG) (Q : Parameters I T p)
    (H : FrameComparison F χ (jac Q.u) α) (ha : ∀ a, SmoothAction Q (α a)) :
    CyclicDifferential (jac Q.u) α := by
  obtain ⟨f,hf,he⟩ := H
  obtain ⟨w,c,hc,ht⟩ := integral_orbit_of_comparison (dual_frame_cyclic F P hfg) f hf
    (fun a u v => differential (jac Q.u) v = α a * differential (jac Q.u) u)
    (fun a => (ha a).differential_stable) he
  exact cyclicDifferential_of_span (w := w) hc ht

end Colmez.Local.Good
