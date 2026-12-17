/-
The proof adapts Axiom Math c578e9b1, Apache-2.0,
New/Derivatives/Vacuum/SignedLineNumberFieldDescent.lean, lines 426–522.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilComplexLine
import New.Derivatives.Vacuum.SignedLineNumberFieldDescent

/-!
# The signed section spans the space of complex sections
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField Complex New New.Space New.Variety New.ThetaTori
  New.CartierDescent ERH.VacuumDescent ERH.VacuumDescent.AppellHumbertLine ERH.VacuumDescent.CubicalFibreModel
namespace Colmez.SignedLine
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {Q : Over (Spec (.of ℂ))} [IsAbelianScheme Q]
    {v : Uniformisation Q (InfinitePlace E × Unit → ℂ)}

set_option maxHeartbeats 1400000 in
theorem spans (lat : v.lattice = realLattice E Unit)
    {I : Type} {L : LineBundle Q.left I}
    (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L)
    (t : L.H0 ℂ)
    (haut : ∀ l ∈ idealLattice E Unit, ∀ z i,
      F.value (z + realImage l) i = ahMultiplier l z * F.value z i)
    (hread : ∀ z i, LandsIn (v.expMap z).left (L.opens i) →
      F.value z i * t.val i (.of ℂ) (v.expMap z).left =
        entireTheta (stdSpace E Unit).vacElem z) :
    ∀ u : L.H0 ℂ, ∃ c : ℂ, u = c • t := by
  classical
  let H := fockForm (InfinitePlace E × Unit)
  let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
  have target : IsAppellHumbert (L := realLattice E Unit) H ψ :=
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have hfin1 : Module.finrank ℂ
      (RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H) = 1 := by
    have h := finrank_thetaPower (E := E) 1 target
    have hψ1 : ψ ^ 1 = ψ := pow_one ψ
    have hH1 : (1 : ℕ) • H = H := one_nsmul H
    rw [hψ1, hH1, one_pow] at h
    exact h
  have hvac_mem : entireTheta (stdSpace E Unit).vacElem ∈
      RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H :=
    (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E Unit)).2
      (stdSpace E Unit).isThetaFunction_vacElem
  have hvac_ne : (⟨entireTheta (stdSpace E Unit).vacElem, hvac_mem⟩ :
      RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H) ≠ 0 := fun h0 ↦
    (stdSpace E Unit).entireTheta_vacElem_ne_zero (congrArg Subtype.val h0)
  intro u
  choose idx hidx using fun z : InfinitePlace E × Unit → ℂ ↦ L.exists_landsIn (v.expMap z).left
  let f (z : InfinitePlace E × Unit → ℂ) : ℂ :=
    F.value z (idx z) * u.val (idx z) (.of ℂ) (v.expMap z).left
  have hf_eq (z : InfinitePlace E × Unit → ℂ) (i : I) (hi : LandsIn (v.expMap z).left (L.opens i)) :
      f z = F.value z i * u.val i (.of ℂ) (v.expMap z).left := by
    have htr := F.transition z (idx z) i (by simpa [atGeneric_eq] using hidx z)
      (by simpa [atGeneric_eq] using hi)
    have hu := u.property.1.2 (idx z) i (.of ℂ) (v.expMap z).left (hidx z) hi
    dsimp only [f]
    rw [hu, ← mul_assoc]
    simpa only [atGeneric_eq] using congrArg (· * u.val i (.of ℂ) (v.expMap z).left) htr
  have hf_mem : f ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H := by
    refine ⟨fun z₀ ↦ ?_, fun l hl z ↦ ?_⟩
    · let i := idx z₀
      have hi : LandsIn (v.expMap z₀).left (L.opens i) := hidx z₀
      have hhol := v.holomorphicAt z₀ (u.property.1.1 i) hi
      have hanF : AnalyticAt ℂ (F.value · i) z₀ := F.analytic z₀ i (by simpa [atGeneric_eq] using hi)
      have han : AnalyticAt ℂ f z₀ :=
        (hanF.mul hhol.2).congr (hhol.1.mono fun w hw ↦ (hf_eq w i hw).symm)
      exact han.differentiableAt
    · obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      have hper : v.expMap (z + realImage γ) = v.expMap z := by
        rw [map_add, (v.eq_zero_iff (realImage γ)).mp
          (lat.symm ▸ hl), add_zero]
      let i := idx z
      have hi : LandsIn (v.expMap z).left (L.opens i) := hidx z
      have hi' : LandsIn (v.expMap (z + realImage γ)).left (L.opens i) := hper ▸ hi
      rw [hf_eq (z + realImage γ) i hi', hf_eq z i hi, hper, haut γ hγ z i, mul_assoc]
      simp only [ahMultiplier, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit),
        H, ψ]
  let v₀ : RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H :=
    ⟨entireTheta (stdSpace E Unit).vacElem, hvac_mem⟩
  let vf : RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H := ⟨f, hf_mem⟩
  have hspan : Submodule.span ℂ ({v₀} : Set _) = ⊤ := by
    have : FiniteDimensional ℂ
        (RealComplexForm.thetaSpace (L := realLattice E Unit) ψ H) :=
      Module.finite_of_finrank_pos (by omega)
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hvac_ne, hfin1]
  have hv_mem : vf ∈ Submodule.span ℂ ({v₀} : Set _) := hspan ▸ trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hfc : ∀ z, f z = c * entireTheta (stdSpace E Unit).vacElem z := fun z ↦
    congrFun (congrArg Subtype.val hc.symm) z
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext i R x
  by_cases hx : LandsIn x (L.opens i)
  · have sep := isSeparatingFamily_atGeneric_of_surjective v.surjective
    have hreg_u : (u.val i).IsRegularOn (L.opens i) := u.property.1.1 i
    have hreg_ct : ((c • t).val i).IsRegularOn (L.opens i) := (c • t).property.1.1 i
    refine sep.pointFn_ext hreg_u hreg_ct (fun z hz ↦ ?_) R x hx
    have hz' : LandsIn (v.expMap z).left (L.opens i) := by simpa [atGeneric_eq] using hz
    have hF_ne : F.value z i ≠ 0 := F.nonzero z i hz
    apply mul_left_cancel₀ hF_ne
    have h1 : F.value z i * u.val i (.of ℂ) (v.expMap z).left =
        c * (F.value z i * t.val i (.of ℂ) (v.expMap z).left) := by
      rw [← hf_eq z i hz', hfc z, hread z i hz']
    have hsmul : (c • t).val i (.of ℂ) (atGeneric (O := ℂ) v.expMap z) =
        c * t.val i (.of ℂ) (v.expMap z).left := by
      simp [H0_smul, atGeneric_eq]
    rw [hsmul, congrFun (atGeneric_eq _) z]
    linear_combination h1
  · rw [u.property.2 i R x hx, (c • t).property.2 i R x hx]

end Colmez.SignedLine
