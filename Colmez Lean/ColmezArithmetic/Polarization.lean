import ColmezArithmetic.MarkedCharts
import Lib.CM.Colmez.CMIsogenyInvariance

/-!
# Comparing the heights of the two models along a polarization

For the isogeny we conjugate the action on the second Lie lattice.
The two index computations then have literally the same right side.
We use Axiom Math's isogeny theorem with its prime-to-p factorizations.
-/
noncomputable section
open New New.Arakelov New.Colmez CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM Module Finset
open scoped Classical Real
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

theorem CyclicFrame.dual [IsCMField E] {e : Fin n → E →ₐ[ℚ] L}
    {M : Submodule (𝓞 L) (Fin n → L)} (h : CyclicFrame e M) :
    CyclicFrame (fun i => dualLabel (e i)) M := by
  let c := integralLabel (conjugation E).val.toAlgHom
  have hi : Function.Involutive c :=
    fun a => RingOfIntegers.ext (IsCMField.complexConj_apply_apply E a)
  refine ⟨fun a => h.stable (c a), ?_, h.primitive⟩
  intro P hp
  obtain ⟨m, hm, hs⟩ := h.cyclic P hp
  refine ⟨m, hm, ?_⟩
  let v := fun a : 𝓞 E => fun i => e i a * m i
  change M ≤ Submodule.span (𝓞 L) (Set.range (v ∘ c)) ⊔ _
  rw [Set.range_comp, hi.surjective.range_eq, Set.image_univ]
  exact hs

namespace HodgeChart
variable {C D : HodgeChart L n} {e : Fin n → E →ₐ[ℚ] L}

theorem paired_heights (h : C.Paired D) :
    IsFaltingsHeight C.A C.z C.height ∧ IsFaltingsHeight D.A D.z D.height := by
  have hc : ∀ σ, IsPeriodDatum C.A C.z σ (Matrix.diagonal (C.t σ)) (C.κ σ) := by
    intro σ
    obtain ⟨u, _, Λ, _, _, hu, _⟩ := h σ
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨u, Λ, hu⟩
  have hd : ∀ σ, IsPeriodDatum D.A D.z σ (Matrix.diagonal (D.t σ)) (D.κ σ) := by
    intro σ
    obtain ⟨_, v, _, _, _, _, hv⟩ := h σ
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨v, _, hv⟩
  exact ⟨⟨_, C.det, C.κ, C.pos, hc, C.height_eq hc⟩, ⟨_, D.det, D.κ, D.pos, hd, D.height_eq hd⟩⟩

theorem index_eq (hi : Function.Injective e)
    (hm : IsLocallyMonogenic (fun i => integralLabel (e i)))
    (hc : CyclicFrame e C.lattice) (hd : CyclicFrame e D.lattice) :
    C.index = D.index ∧ C.index ≠ 0 := by
  let τ := fun i => integralLabel (e i)
  have hi' : Function.Injective τ := family_injective hi
  have hs (B : HodgeChart L n) (h : CyclicFrame e B.lattice) :
      B.index ^ 2 = ∏ i, (eigenProd τ i).absNorm :=
    relIndex_coordLattice_sq_of_cyclic (O := 𝓞 L) (K := L) RingOfIntegers.coe_injective
      τ hi' hm _ B.fg h.stable h.cyclic h.primitive
  have he := (hs C hc).trans (hs D hd).symm
  refine ⟨by nlinarith only [he], ?_⟩
  have hn : C.index ^ 2 ≠ 0 := by
    rw [hs C hc]
    exact prod_ne_zero_iff.mpr fun i _ =>
      mt Ideal.absNorm_eq_zero_iff.mp (eigenProd_ne_bot hi' i)
  exact fun h => hn (by rw [h]; norm_num)

/-- The second CM action here is the one for which the polarization
is linear. Its eigencharacters agree with those of the first scheme. -/
structure Isogeny (C D : HodgeChart L n) (e : Fin n → E →ₐ[ℚ] L) where
  [action : ModuleObj (𝓞 E) C.A]
  [action' : ModuleObj (𝓞 E) D.A]
  m : 𝓞 E → Matrix (Fin n) (Fin n) (of L)
  m' : 𝓞 E → Matrix (Fin n) (Fin n) (of L)
  hC : IsLieChart C.A (genericBase L) C.V C.z m
  hD : IsLieChart D.A (genericBase L) D.V D.z m'
  label : ∀ a : 𝓞 E, ∀ i, m a i i = e i a
  label' : ∀ a : 𝓞 E, ∀ i, m' a i i = e i a
  f : C.A ⟶ D.A
  [additive : IsAdditive f]
  c : Fin n → L
  nonzero : ∀ i, c i ≠ 0
  tangent : LinearMap.toMatrix' (tangentMapₗ f D.z hC hD (genDualBase_eq L)) = Matrix.diagonal c
  degree : ℕ
  degree_ne : degree ≠ 0
  kernel : ∀ σ : L →+* ℂ, Nat.card (compHom f (T := Over.mk (complexBase σ))).ker = degree
  factor : ∀ p : ℕ, p.Prime → HasPrimeToPFactorisation (E := E) p f degree hC hD

theorem Isogeny.heights (u : Isogeny C D e) (hi : Function.Injective e)
    (hm : IsLocallyMonogenic (fun i => integralLabel (e i)))
    (hc : CyclicFrame e C.lattice) (hd : CyclicFrame e D.lattice)
    (hpair : C.Paired D) (hn : 2 * n = finrank ℚ E) :
    D.height = C.height := by
  let _ := u.action
  let _ := u.action'
  let _ := u.additive
  obtain ⟨hidx, hne⟩ := index_eq hi hm hc hd
  obtain ⟨ha, hb⟩ := paired_heights hpair
  exact IsFaltingsHeight.eq_of_cm_isogeny C.sm D.sm u.f u.hC u.hD
    (fun i => (e i).toRingHom) u.label u.label' hc.primitive hd.primitive u.nonzero
    u.tangent u.degree_ne u.kernel u.factor hidx hne (by rwa [Fintype.card_fin]) ha hb

end HodgeChart
end Colmez
