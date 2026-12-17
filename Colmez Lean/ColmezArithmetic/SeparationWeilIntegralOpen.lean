/-
Adapted from Axiom Math c578e9b1, New/Derivatives/Vacuum/
IntegralCMStageCyclicLie.lean and GlobalCMModelToTheta.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilRechart
import New.Derivatives.Vacuum.DivisionPairingSpecialization
import New.Derivatives.Vacuum.YuanZhangCyclicLatticeIndex
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.TotallyRealBase
import Lib.PadicHodge.PeriodRings.Ainf

/-!
# A global chart at zero without a global generator

At a geometric finite place we require some nonzero specialization.
The chosen sections may vary with the place. Generation on the
valuative base recovers an integral section generating the prescribed
power along the entire zero section by flat descent and approximation.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum.Origin
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

private theorem exists_padicPlace_of_prime (p : ℕ)
    [hp : Fact p.Prime] (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (hpQ : (p : 𝓞 K) ∈ Q) :
    ∃ pl : PadicPlace p, ∀ x : 𝓞 K, x ∈ Q ↔ ‖pl.ιₚ (σ (x : K))‖ < 1 := by
  have hQ0 : Q ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.mem_bot] at hpQ
    exact hp.out.ne_zero (by exact_mod_cast hpQ)
  let w : FinPlace K := ⟨Q, hQ.isPrime, hQ0⟩
  have hw : w ∈ finPlacesAbove K p := (mem_finPlacesAbove_iff hp.out).2 hpQ
  have pos : 0 < (Finset.univ.filter fun f : K →ₐ[ℚ] PadicAlgCl p ↦
      placeOfEmb f.toRingHom = w).card := by
    rw [card_filter_placeOfEmb_eq_localDeg K hw]
    exact Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp pos
  have hfw : placeOfEmb f.toRingHom = w := (Finset.mem_filter.mp hf).2
  have : Countable K :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ K).equivFun.injective
  obtain ⟨iso, hiso⟩ := New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
    σ f.toRingHom σ.injective f.injective
  refine ⟨⟨(algebraMap (PadicAlgCl p) ℂ_[p]).comp iso.toRingHom⟩, fun x ↦ ?_⟩
  have h1 : iso (σ (x : K)) = f (x : K) := hiso (x : K)
  change x ∈ w.asIdeal ↔ ‖algebraMap (PadicAlgCl p) ℂ_[p] (iso (σ (x : K)))‖ < 1
  rw [h1, ← hfw, mem_placeOfEmb, norm_algebraMap']
  rfl

set_option maxHeartbeats 2000000 in
theorem chart_of_reductions (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ t : M.line.H0 (𝓞 K),
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) t.property.1 ≠ 0) :
    ∃ N : LineBundle M.group.left (Option M.chart), N.picClass = M.line.picClass ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group).left (N.opens none) := by
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ M.group.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group).left
  have based : o ≫ M.group.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ M.group).w
  have hpower : ∀ N : ℕ, 2 ≤ N →
      ∃ t : (Fin N → M.chart) → PointFn M.group.left, (M.line.pow N).IsSection t ∧
        ((M.line.pow N).pull o).IsFrame (fun i ↦ (t i).pull o) := by
    intro N hN
    let L := M.line.pow N
    have hsec : ∃ t : L.H0 (𝓞 K), ∀ i (B : CommRingCat) (a : 𝓞 K →+* B),
        LandsIn (specMap a ≫ o) (L.opens i) →
          t.val i B (specMap a ≫ o) = ∏ j, M.rigidification (i j) B (specMap a) := by
      apply CubePerf.DedekindUniq.exists_section_extending_frame M.group o based L
        (origin_power_frame M.line M.rigidified N)
      intro Q max
      have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField K)
      obtain ⟨p, hp, hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem max.isPrime (Ideal.absNorm Q)
        (mt Ideal.absNorm_eq_zero_iff.1 hQ0) (Ideal.absNorm_mem Q)
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨pl, hpl⟩ := exists_padicPlace_of_prime σ p Q hpQ
      let _ : PadicPlace p := pl
      let V := embValRing (p := p)
      let κ := IsLocalRing.ResidueField (valRingCp p)
      let toVal : V →+* valRingCp p :=
        (ιₚ.comp (embValRing (p := p)).subtype).codRestrict (valRingCp p) fun x ↦ x.property
      let g : 𝓞 K →+* V := (σ.comp (algebraMap (𝓞 K) K)).codRestrict
        embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
      let f : V →+* κ := (IsLocalRing.residue (valRingCp p)).comp toVal
      have ker : RingHom.ker (f.comp g) = Q := by
        ext x
        rw [RingHom.mem_ker, hpl x]
        change IsLocalRing.residue (valRingCp p) (toVal (g x)) = 0 ↔ _
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          New.isUnit_integer_iff_norm_eq_one]
        have le : ‖((toVal (g x) : valRingCp p) : ℂ_[p])‖ ≤ 1 := (toVal (g x)).2
        change ¬ ‖pl.ιₚ (σ (x : K))‖ = 1 ↔ ‖pl.ιₚ (σ (x : K))‖ < 1
        exact ⟨fun h ↦ lt_of_le_of_ne le h, fun h ↦ h.ne⟩
      have hflat : g.Flat := by
        let _ := g.toAlgebra
        have inj : Function.Injective g :=
          fun x y h ↦ Subtype.ext (σ.injective (congrArg (fun t : V ↦ (t : ℂ)) h))
        let _ : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.of_smul_eq_zero fun r v hv ↦ by
          change g r * v = 0 at hv
          exact (mul_eq_zero.mp hv).imp_left fun h ↦ inj (h.trans (map_zero g).symm)
        exact inferInstanceAs (Module.Flat (𝓞 K) V)
      let A := arcGroup σ M p
      let π := arcProjection σ M p
      have square : IsPullback π A.hom M.group.hom (specMap g) := IsPullback.of_hasPullback _ _
      let zpt := specMap (f.comp g) ≫ o
      have compat : zpt ≫ M.group.hom = specMap f ≫ specMap g := by
        rw [show zpt = specMap (f.comp g) ≫ o from rfl, Category.assoc, based, Category.comp_id]
        exact Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)
      let x : Spec (.of κ) ⟶ A.left := pullback.lift zpt (specMap f) compat
      have hx : x ≫ π = zpt := pullback.lift_fst ..
      have line : arcPower σ M p N = L.pull π := (LineBundle.pull_pi ..).symm
      obtain ⟨t,ht⟩ := prim p
      have gen := exists_generators_arcPower t.property.1 par hN ht
      rw [line] at gen
      obtain ⟨T, _, v, hv⟩ := gen
      obtain ⟨i, hi⟩ := (L.pull π).exists_landsIn x
      obtain ⟨j, hj⟩ := hv i κ x hi
      have _ : CompactSpace M.group.left := QuasiCompact.compactSpace_of_compactSpace M.group.hom
      have _ : QuasiSeparatedSpace M.group.left :=
        (quasiSeparated_iff_quasiSeparatedSpace M.group.hom).mp inferInstance
      obtain ⟨n, c, u, hu⟩ :=
        CubePerf.DedekindUniq.exists_sum_sections_of_flat g hflat M.group A π square L (v j)
      have equality := hu i (.of κ) x hi
      have chosen : ∃ h : Fin n, (u h).val i (.of κ) (x ≫ π) ≠ 0 := by
        by_contra! none
        exact hj (equality.trans (Finset.sum_eq_zero fun h _ ↦ by rw [none h, mul_zero]))
      obtain ⟨h, nonzero⟩ := chosen
      refine ⟨κ, inferInstance, f.comp g, ker, u h, i, ?_, ?_⟩
      · change LandsIn zpt (L.opens i)
        exact hx ▸ landsIn_preimage.mp hi
      · change (u h).val i (.of κ) zpt ≠ 0
        exact hx ▸ nonzero
    obtain ⟨v, hv⟩ := hsec
    refine ⟨v.val, v.property.1, v.property.1.pull o, ?_⟩
    intro i B t ht
    let a := (Spec.preimage t).hom
    have eqt : specMap a = t := Spec.map_preimage t
    change IsUnit (v.val i B (t ≫ o))
    have ev := hv i B a (eqt ▸ landsIn_preimage.mp ht)
    rw [eqt] at ev
    rw [ev]
    exact (origin_power_frame M.line M.rigidified N).2 i B t ht
  obtain ⟨U,ho,w,hw⟩ := open_of_power_sections M.line hpower
  exact rechart M.line U ho w hw

end Colmez.Vacuum.Origin
