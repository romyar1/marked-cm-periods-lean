import ColmezArithmetic.SeparationVacuumSquare
import ColmezArithmetic.SeparationVacuumCoordinate

/-!
# A geometric criterion for the comparison at a single similitude

The two squares have the same morphism of algebraic power models.
A Picard identity replaces the comparison of Taylor readings.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ) {F G : Series E}

def SimilitudeSquare (a : Similitude E) (X : C.ReadingAt ρ C' s t F G 1)
    (Y : C.ReadingAt ρ C' s t F G a.b) : Prop :=
  ∃ f : Y.D.A.left ⟶ X.D.A.left,
    Y.D.L.picClass = X.D.L.picClass.pull f ∧
    X.b.Realizes Y.b f a.a ∧ X.b'.Realizes Y.b' f a.a

set_option maxHeartbeats 1000000 in
theorem proportional_of_square (a : Similitude E) (X : C.ReadingAt ρ C' s t F G 1)
    (Y : C.ReadingAt ρ C' s t F G a.b) (h : C.SimilitudeSquare ρ C' s t a X Y) :
    C.Proportional ρ C' s t a X Y := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  obtain ⟨p,hp⟩ := X.nonvanishing
  obtain ⟨T,hT⟩ := exists_lift_between X.D.L Y.D.L f hf
  obtain ⟨c,hc⟩ := X.b.taylor_square Y.b hT a.a a.norm h₁ X.lattice Y.lattice p s
  obtain ⟨d,hd⟩ := X.b'.taylor_square Y.b' hT a.a a.norm h₂ X.lattice' Y.lattice' p
    (t ∘ (places E ρ).symm)
  refine ⟨p,T p,c,d,hp,hc,fun v => ?_⟩
  have he : (fun i : InfinitePlace E × Unit => ρ (a.eigen i.1) * v i) ∘
      Prod.map (places E ρ).symm id =
        diagonal (E := Fibre E ρ) a.a (v ∘ Prod.map (places E ρ).symm id) := by
    funext i
    obtain ⟨w,j⟩ := i
    obtain ⟨w,rfl⟩ := (places E ρ).surjective w
    change ρ (a.eigen ((places E ρ).symm (places E ρ w))) *
        v ((places E ρ).symm (places E ρ w),j) =
      Φ (places E ρ w) (a.a : E) * v ((places E ρ).symm (places E ρ w),j)
    rw [Equiv.symm_apply_apply,Similitude.eigen,places_apply]
  rw [he,hd]

def GeometricLaw : Prop :=
  ∃ (F G : Series E) (a : Similitude E) (X : ∀ N : ℕ, N ≠ 0 → C.ReadingAt ρ C' s t F G N),
    F.constantCoeff = 1 ∧ G.constantCoeff = 1 ∧
    C.SimilitudeSquare ρ C' s t a (X 1 one_ne_zero) (X a.b (by have := a.large; omega))

theorem single_of_geometric (h : C.GeometricLaw ρ C' s t) : C.SingleLaw ρ C' s t := by
  obtain ⟨F,G,a,X,hf,hg,hs⟩ := h
  exact ⟨F,G,a,X,hf,hg,C.proportional_of_square ρ C' s t a _ _ hs⟩

end IntegralSection.Chart
end Colmez.Vacuum
