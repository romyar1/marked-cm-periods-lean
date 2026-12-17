import ColmezArithmetic.RationalPresentation
import SharedLean.CM.KrullRestriction
import SharedLean.DirectedFactor

/-!
# Factoring through the compositum of all CM fields

Use the Krull topology on the absolute Galois group. A locally
constant function invariant under equality on the CM compositum
already factors through one finite Galois CM extension.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez

def cmCompositum : Subfield Qbar := sSup {M | ∃ (K : Type) (_ : Field K)
    (_ : NumberField K) (_ : IsCMField K) (j : K →ₐ[ℚ] Qbar), M = j.fieldRange.toSubfield}

def ThroughCM (f : RationalClass) : Prop :=
  ∀ g h : AbsoluteAut, (∀ x ∈ cmCompositum, g x = h x) → f g = f h

structure CMQuotient where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [gal : IsGalois ℚ K]
  [cm : IsCMField K]
  j : K →ₐ[ℚ] Qbar

attribute [instance] CMQuotient.field CMQuotient.number CMQuotient.gal CMQuotient.cm

instance : Nonempty CMQuotient := by
  obtain ⟨K,hk,hn,hg,hc,j,_⟩ := FromCMQuotient.one
  exact ⟨⟨K,j⟩⟩

theorem cmCompositum_agree {g h : AbsoluteAut} :
    (∀ x ∈ cmCompositum, g x = h x) ↔
    ∀ M : CMQuotient, restrictAlong M.j g = restrictAlong M.j h := by
  constructor
  · intro he M
    have hl : M.j.fieldRange.toSubfield ≤ cmCompositum :=
      le_sSup (s := {N | ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (_ : IsCMField K) (j : K →ₐ[ℚ] Qbar), N = j.fieldRange.toSubfield})
        ⟨M.K,inferInstance,inferInstance,inferInstance,M.j,rfl⟩
    exact AlgEquiv.ext fun x => M.j.injective ((restrictAlong_apply M.j g x).trans
      ((he _ (hl ⟨x,rfl⟩)).trans (restrictAlong_apply M.j h x).symm))
  · intro he
    change cmCompositum ≤ RingHom.eqLocusField g.toRingEquiv.toRingHom h.toRingEquiv.toRingHom
    apply sSup_le
    rintro _ ⟨K,_,_,_,j,rfl⟩ x ⟨y,rfl⟩
    obtain ⟨L,_,_,_,_,k,a,_,ha,_⟩ := common_galois_cm j j
    have eq : restrictAlong k g = restrictAlong k h := he ⟨L,k⟩
    change g (j y) = h (j y)
    rw [← ha,AlgHom.comp_apply,← restrictAlong_apply k g,← restrictAlong_apply k h,eq]

theorem cmQuotient_directed (M N : CMQuotient) :
    ∃ R : CMQuotient, ∀ g h : AbsoluteAut, restrictAlong R.j g = restrictAlong R.j h →
      restrictAlong M.j g = restrictAlong M.j h ∧ restrictAlong N.j g = restrictAlong N.j h := by
  obtain ⟨L,_,_,_,_,k,a,b,ha,hb⟩ := common_galois_cm M.j N.j
  refine ⟨⟨L,k⟩,?_⟩
  intro g h he
  change restrictAlong k g = restrictAlong k h at he
  rw [← ha,← hb,← restrictAlong_comp,← restrictAlong_comp,← restrictAlong_comp,← restrictAlong_comp,he]
  exact ⟨rfl,rfl⟩

theorem ThroughCM.finite {f : RationalClass} (h : ThroughCM f) (hf : IsLocallyConstant f) :
    ∃ M : CMQuotient, ∀ x y, restrictAlong M.j x = restrictAlong M.j y → f x = f y :=
  SharedLean.directed_factor hf (fun M : CMQuotient => restrictAlong M.j)
    (fun _ => restrictAlong_locallyConstant _) cmQuotient_directed
    (fun x y he => h x y (cmCompositum_agree.mpr he))

end Colmez
