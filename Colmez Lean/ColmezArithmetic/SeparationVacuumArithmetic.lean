import ColmezArithmetic.SeparationVacuumSpecialization

/-!
# Number-field section expansions and the marked division points

At each power, use a single model over a number field. The two
uniformizations may have different lattices and the ordinary
algebraic Taylor series are read at their respective embeddings.
The geometric data identify division points. No conditions on the
lifts of translations, their scalars or their germs are required.
-/

noncomputable section
open New New.Space NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

def FibreMap.embedding : D.k →+* ℂ :=
  (algebraMap X.O ℂ).comp (Spec.preimage b.base).hom

theorem FibreMap.algebraic (P : MvPowerSeries (InfinitePlace E) D.k) :
    DefinedOver algebraics (P.map b.embedding) := by
  intro d
  rw [coeff_map]
  exact mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (coeff d P)).algHom b.embedding.toRatAlgHom)

end PowerBase

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

/-- The level may require a larger field for each N. The embeddings
of its actual algebraic sections differ by the prescribed ρ. -/
def AlgebraicLaw : Prop :=
  ∃ F G : Series E, FrameLaw ρ F G ∧
    ∀ N : ℕ, N ≠ 0 → ∃ (D : PowerBase N)
      (X : PullbackModel E N D.Sections D.J) (Y : PullbackModel (Fibre E ρ) N D.Sections D.J)
      (b : D.FibreMap X) (b' : D.FibreMap Y) (r : D.Sections),
      b'.embedding = (ρ : ℂ →+* ℂ).comp b.embedding ∧
      X.u.lattice = realLattice E Unit ∧ Y.u.lattice = realLattice (Fibre E ρ) Unit ∧
      X.read r = C.read H.S ∘ multiplication E N ∧
      Y.read r = C'.read H.S ∘ multiplication (Fibre E ρ) N ∧
      (∀ q : D.Sections, ∃ P : MvPowerSeries (InfinitePlace E) D.k,
        (∀ v : TorusSpace E, arcTaylor (X.read q) s v =
          line (fun w => v (w,())) (P.map b.embedding * F ^ ((2 * N) ^ 2))) ∧
        (∀ v : TorusSpace E, arcTaylor (Y.read q) (t ∘ (places E ρ).symm)
            (v ∘ Prod.map (places E ρ).symm id) =
          line (fun w => v (w,())) (P.map b'.embedding * G ^ ((2 * N) ^ 2)))) ∧
      (∀ (u : Unit → E) (u' : Unit → Fibre E ρ), N • u ∈ idealLattice E Unit →
        Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' →
          ∃ z : D.Points, b.change.pullSection z = X.u.expMap (halfPoint N u) ∧
            b'.change.pullSection z = Y.u.expMap (halfPoint N u'))

set_option maxHeartbeats 800000 in
theorem theta_of_algebraic (h : C.AlgebraicLaw ρ C' s t) : C.ThetaLaw ρ C' s t := by
  obtain ⟨F,G,hFG,h⟩ := h
  refine ⟨F,G,hFG,fun N hN => ?_⟩
  obtain ⟨D,X,Y,b,b',r,hb,hx,hy,hr,hr',hP,ht⟩ := h N hN
  refine ⟨D.Sections,D.J,X,Y,r,D.fibre_pulled X b hx,D.fibre_pulled Y b' hy,
    hr,hr',fun q => ?_,fun u u' hu ha => ?_⟩
  · obtain ⟨P,hx,hy⟩ := hP q
    refine ⟨P.map b.embedding,b.algebraic P,hx,fun v => ?_⟩
    rw [hy, hb, MvPowerSeries.map_map]
  · obtain ⟨z,hz,hz'⟩ := ht u u' hu ha
    exact D.projective X b Y b' hx hN u u' hu z hz hz'

theorem division_of_algebraic (h : C.AlgebraicLaw ρ C' s t) : C.DivisionLaw ρ C' s t :=
  C.division_of_theta ρ C' s t (C.theta_of_algebraic ρ C' s t h)

end IntegralSection.Chart
end Colmez.Vacuum
