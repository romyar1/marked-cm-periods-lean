/-
The coordinate-action calculation is adapted from Axiom Math,
erh-totally-real, revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301,
Apache-2.0, lean/New/Derivatives/Vacuum/CMPrimeTorsion.lean, lines 314–354.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ExtensionBaseRows
import ColmezArithmetic.ExtensionBaseTorsion
import Lib.GroupScheme.Raynaud.CMKernelComponents
import Lib.GroupScheme.Raynaud.ChartCharacterQuotient
import Lib.GroupScheme.Raynaud.LocalPresentation
import Lib.Shimura.AbelianScheme.CMScalarIsogeny

/-!
# Raynaud rows from geometric torsion counts

We use the cotangent quotient of the prime kernel itself. This gives
separating rows on the ideal-nullspace, which is enough for cyclicity.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.Raynaud Matrix
open scoped Classical
attribute [local instance] Ideal.Quotient.field ValuationRing.isLocalRing
namespace Colmez.Generator
variable {E R : Type} [Field E] [NumberField E] [CommRing R] [IsDomain R]
    [ValuationRing R] [CharZero R] [Algebra R ℂ]
    {A : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left,U)}
    {m : 𝓞 E → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z m)

include chart in
open Fin.NatCast in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1800000 in
theorem raynaud_rows (p : ℕ) [Fact p.Prime] (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal)
    (ι : 𝓞 E ⧸ w.asIdeal →+* IsLocalRing.ResidueField R)
    (ξ : MulChar (𝓞 E ⧸ w.asIdeal) R) (hξ : ∀ t, IsLocalRing.residue R (ξ t) = ι t)
    (hcard : Nat.card (Submodule.torsionBySet (𝓞 E) (specOver R ℂ ⟶ A) w.asIdeal) =
      Fintype.card (𝓞 E ⧸ w.asIdeal)) :
    let Ω := IsLocalRing.ResidueField R
    let ρ := IsLocalRing.residue R
    ∃ (J : Type) (G : J → κ → Ω) (μ : J → Ω) (a : 𝓞 E),
      Function.Injective μ ∧
      (∀ j v, (∀ b ∈ w.asIdeal, (m b).map ρ *ᵥ v = 0) →
        G j ⬝ᵥ ((m a).map ρ *ᵥ v) = μ j * (G j ⬝ᵥ v)) ∧
      ∀ v, (∀ b ∈ w.asIdeal, (m b).map ρ *ᵥ v = 0) →
        (∀ j, G j ⬝ᵥ v = 0) → v = 0 := by
  let F := 𝓞 E ⧸ w.asIdeal
  let ρ := IsLocalRing.residue R
  have : CharP (𝓞 E ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hw)
  obtain ⟨B,j,group,module,hfin,hflat,closed,additive,represents,_,scalar,bases⟩ :=
    exists_primeKernel_components_of_card (A := A) (K := ℂ) w ι
      (fun a ha => isIsogeny_orderScalar a ha) hcard
  let := group
  let := module
  let := Over.mono_of_mono_left j
  let := affineBialgebra R B
  let V := affineVectorSpaceAction (F := F) R B
  obtain ⟨r,χ,x,δ,card,lift,gen,_,_,_,_,_,_,_,_,_,e,coords⟩ :=
    presentation_of_character_bases V (p := p) ι ξ hξ bases
  obtain ⟨c,equivariant⟩ := represents.exists_cotangentChartEquiv chart
  obtain ⟨u,sep⟩ := exists_tame_separator card ι χ lift
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u : F)
  let ε := affineCounit R B
  let t := affineScalar R B (u : F)
  have ht : ε.comp t = ε := by
    apply specOver.map_bijective.injective
    simp [ε,t,← specOver.map_comp]
  have hq : IsUnit ((Fintype.card F : R) - 1) := by
    rw [← _root_.Raynaud.card_units_cast]
    exact isUnit_card_units_of_embedding ι
  have mem (i : Fin r) : x i ∈ V.component (χ ^ p ^ i.val) := by
    rw [gen]
    exact Submodule.mem_span_singleton_self _
  have aug (i : Fin r) : x i ∈ sectionIdeal ε :=
    (V.mem_component_iff hq).mp (mem i) |>.1
  have eig (i : Fin r) : t (x i) = (χ u ^ p ^ i.val) • x i := by
    simpa [V,t,affineVectorSpaceAction_apply,MulChar.pow_apply_coe] using
      ((V.mem_component_iff hq).mp (mem i)).2 u
  let S := chartIdealRelations w.asIdeal m
  let D := c.symm.trans e
  let f := D.toLinearMap.comp S.mkQ
  have ker : f.ker = S := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr D.injective), Submodule.ker_mkQ]
  have compat : specOver.map t ≫ j = a • j := by
    rw [spec_affineScalar, ← ha]
    simpa using scalar _ a (𝟙 _)
  have action (k : κ) (l : Fin r) : f (m a k) l = (χ u ^ p ^ l.val) • f (Pi.single k 1) l := by
    change e (c.symm (S.mkQ (m a k))) l = _ • e (c.symm (S.mkQ (Pi.single k 1))) l
    rw [← equivariant a t ht compat k]
    exact sectionMap_coordinates ε x aug _ e coords t ht _ eig _ l
  obtain ⟨G,hG,hsep⟩ := separating (Ω := IsLocalRing.ResidueField R) (I := w.asIdeal)
    (m := m) (a := a) (w := fun i : Fin r => χ u ^ p ^ i.val) f
    (D.surjective.comp S.mkQ_surjective) ker action
  refine ⟨Fin r,G,fun i => ρ (χ u ^ p ^ i.val),a,?_,hG,hsep⟩
  intro i j he
  by_contra hne
  have h := (sep i j hne).map ρ
  change ρ (χ u ^ p ^ i.val) = ρ (χ u ^ p ^ j.val) at he
  rw [map_sub,he,sub_self] at h
  exact not_isUnit_zero h

end Colmez.Generator
