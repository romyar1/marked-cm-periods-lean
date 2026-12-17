import ColmezArithmetic.SeparationExpansionRegular
import Lib.General.Algebra.CountableOrbitDescent

/-!
# Rationality of a regular germ

Marked tangent vectors defined over a number field have a common
Taylor series over that field in any two of its complex fibres.
The fixed-field argument uses Axiom Math's
`New.CountableOrbit.mem_range_of_forall_apply_eq`.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E E' : Type} [Field E] [Field E'] [CMType E] [CMType E']
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E' N D.Sections D.J}
    (b : D.FibreMap X) (b' : D.FibreMap Y)
    {I : Type} (e : InfinitePlace E ≃ I) (e' : InfinitePlace E' ≃ I)
    (r r' : I → ℂ)

/-- The derivatives of functions in one affine neighbourhood on the
marked coordinate vectors are the two readings of the same scalars. -/
def CommonTangent : Prop :=
  ∃ U : D.A.left.Opens, IsAffineOpen U ∧ LandsIn (b.point 0) U ∧
    LandsIn (b'.point 0) U ∧
    ∀ (a : Γ(D.A.left,U)) (i : I), ∃ c : D.k,
      b.first e r (PointFn.ofSection a) (Pi.single i 1) = b.embedding c ∧
      b'.first e' r' (PointFn.ofSection a) (Pi.single i 1) = b'.embedding c

variable {b b' e e' r r'} [Fintype I]

set_option maxHeartbeats 1000000 in
theorem CommonTangent.regular (h : b.CommonTangent b' e e' r r')
    (τ : ℂ ≃+* ℂ) (hτ : b'.embedding = (τ : ℂ →+* ℂ).comp b.embedding)
    {g : PointFn D.A.left} {V : D.A.left.Opens} (hg : g.IsRegularOn V)
    (hV : LandsIn (b.point 0) V) (hV' : LandsIn (b'.point 0) V) :
    ∃ P : MvPowerSeries I D.k,
      b.Along e r g (P.map b.embedding) ∧ b'.Along e' r' g (P.map b'.embedding) := by
  obtain ⟨U,ha,hx,hy,ht⟩ := h
  obtain ⟨P,hP⟩ := b.exists_along e r hg hV
  obtain ⟨Q,hQ⟩ := b'.exists_along e' r' hg hV'
  have he : P.map (τ : ℂ →+* ℂ) = Q := hP.map hQ τ hτ ha hx hy (fun a i => by
    obtain ⟨c,hc,hc'⟩ := ht a i
    rw [hc,hc',hτ]
    rfl) hg hV hV'
  let : Algebra D.k ℂ := b.embedding.toAlgebra
  have hs (d : I →₀ ℕ) : ∃ a : D.k, b.embedding a = coeff d P := by
    apply CountableOrbit.mem_range_of_forall_apply_eq (K := D.k)
    intro σ
    have hf : b.embedding = σ.toRingEquiv.toRingHom.comp b.embedding :=
      RingHom.ext fun c => (σ.commutes c).symm
    have hσ : P.map σ.toRingEquiv.toRingHom = P :=
      hP.map hP σ.toRingEquiv hf ha hx hx (fun a i => by
        obtain ⟨c,hc,_⟩ := ht a i
        rw [hc]
        exact σ.commutes c) hg hV hV
    exact (coeff_map σ.toRingEquiv.toRingHom d P).symm.trans (congrArg (coeff d) hσ)
  choose p hp using hs
  let R : MvPowerSeries I D.k := p
  have hr : R.map b.embedding = P := by
    ext d
    rw [coeff_map]
    exact hp d
  refine ⟨R,hr.symm ▸ hP,?_⟩
  rw [hτ,← MvPowerSeries.map_map,hr,he]
  exact hQ

end PowerBase.FibreMap
end Colmez.Vacuum
