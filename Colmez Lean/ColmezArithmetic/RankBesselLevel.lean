import ColmezArithmetic.RankBesselIntegral
import Lib.Adelic.Unitary.CongruenceLevels

/-!
# Refining the finite partition

At every odd grading, the Bessel character is trivial on a sufficiently
small open subgroup of the finite Bessel group. Continuity of the Levi
projection imposes the source level at the same time. These conditions
hold on the intersection with a principal subgroup of the ambient group.
-/

noncomputable section
open New New.Space New.Grading NumberField Filter
open scoped Classical

namespace Colmez.RankChain
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) (J : Subgroup (Gf E ι)) (K : Subgroup (Gf E X))

def finiteBessel : Y.besselFin →* Y.besselGroup :=
  Y.besselProdEquiv.toMonoidHom.comp (MonoidHom.inr _ _)

omit [WeilData E] [Fintype X] in
@[fun_prop] theorem continuous_finiteBessel : Continuous (finiteBessel Y) :=
  Y.besselProdEquiv.continuous.comp (continuous_const.prodMk continuous_id)

def unipPart (r : Y.besselGroup) : G E ε := r.val * (Y.inclX (Y.leviPart r))⁻¹

omit [WeilData E] in
@[fun_prop] theorem continuous_unipPart : Continuous (unipPart Y) :=
  continuous_subtype_val.mul (Y.continuous_inclX.comp Y.continuous_leviPart).inv

omit [WeilData E] in
theorem finite_leviPart (k : Y.besselFin) :
    Y.leviPart (finiteBessel Y k) = (1,(Y.leviPart (finiteBessel Y k)).2) := by
  let r := finiteBessel Y k
  let u := unipPart Y r
  have hu : ((1,u.2) : G E ε) ∈ Y.unipotent :=
    Y.mk_one_snd_mem_unipotent (Y.mul_inv_inclX_leviPart_mem r)
  have he : r.val = (1,u.2) * Y.inclX (1,(Y.leviPart r).2) := by
    rw [Y.inclX_mk_one_snd, Prod.mk_mul_mk, one_mul]
    have h : u.2 * (Y.inclX (Y.leviPart r)).2 = r.val.2 :=
      congrArg Prod.snd (inv_mul_cancel_right r.val (Y.inclX (Y.leviPart r)))
    rw [h]
    rfl
  have h : r = ⟨(1,u.2) * Y.inclX (1,(Y.leviPart r).2),
      mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup _)⟩ := Subtype.ext he
  exact (congrArg Y.leviPart h).trans (Y.leviPart_mul_inclX hu _)

private def phase (r : Y.besselGroup) : Circle :=
  stdAddChar E (↑(WeilData.j / 2 : E) * (Y.shift * V.ratCoordMatrix (unipPart Y r)).trace)

private theorem phase_coe (r : Y.besselGroup) : (phase Y r : ℂ) =
    Y.unipotentChar (unipPart Y r) := rfl

def besselCharacter (hs : Odd s) : Y.besselGroup →* Circle where
  toFun := phase Y
  map_one' := by
    apply Subtype.ext
    change Y.unipotentChar (unipPart Y 1) = 1
    have h : unipPart Y 1 = 1 := by simp [unipPart]
    rw [h, Y.unipotentChar_of_mem_Gamma (one_mem _)]
  map_mul' p r := by
    apply Subtype.ext
    rw [Circle.coe_mul, phase_coe, phase_coe, phase_coe]
    exact character_factor Y hs p r

@[fun_prop] theorem continuous_besselCharacter : Continuous (besselCharacter Y hs) :=
  continuous_induced_rng.mpr (Y.continuous_unipotentChar.comp (continuous_unipPart Y))

private theorem subgroup_nonarch {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (H : Subgroup G) : NonarchimedeanGroup H where
  is_nonarchimedean _ h := by
    obtain ⟨U,hU,hsub⟩ := (mem_nhds_induced _ _ _).mp h
    obtain ⟨L,hL⟩ := NonarchimedeanGroup.is_nonarchimedean _ hU
    exact ⟨⟨L.toSubgroup.comap H.subtype, L.isOpen.preimage continuous_subtype_val⟩,
      fun _ hx ↦ hsub (hL hx)⟩

include hs in
set_option maxHeartbeats 700000 in
theorem exists_bessel_level [IsLevel J] [IsLevel K] :
    ∃ L : Subgroup (Gf E ι), IsLevel L ∧ L ≤ J ∧ BesselLevel Y L K := by
  have : NonarchimedeanGroup Y.besselFin := subgroup_nonarch _
  let χ := (besselCharacter Y hs).comp (finiteBessel Y)
  have hχ : Continuous χ := (continuous_besselCharacter Y hs).comp (continuous_finiteBessel Y)
  have ha : ∀ᶠ k in nhds (1 : Y.besselFin), (Y.leviPart (finiteBessel Y k)).2 ∈ K :=
    (((Y.continuous_leviPart.comp (continuous_finiteBessel Y)).snd).tendsto 1).eventually
      (IsLevel.isOpen.mem_nhds (by simp))
  have hall := (char_eventually_eq_one χ hχ).and ha
  obtain ⟨U,hU,hsub⟩ := (mem_nhds_induced _ _ _).mp hall
  have hJ : (J : Set (Gf E ι)) ∈ nhds 1 := IsLevel.isOpen.mem_nhds J.one_mem
  obtain ⟨M,hM,hL⟩ := exists_principalLevel_subset (inter_mem hU hJ)
  have hn : Fact ((M : 𝓞 E) ≠ 0) := ⟨by exact_mod_cast hM⟩
  refine ⟨principalLevel ι (M : 𝓞 E), inferInstance, fun _ hk ↦ (hL hk).2, ?_⟩
  intro k hk
  obtain ⟨hc,hk'⟩ := @hsub k (hL hk).1
  let r := finiteBessel Y k
  have hu : Y.unipotentChar (unipPart Y r) = 1 := congrArg (fun z : Circle ↦ (z : ℂ)) hc
  refine ⟨unipPart Y r,Y.mul_inv_inclX_leviPart_mem r,(Y.leviPart r).2,hk',hu,?_⟩
  have he : Y.leviPart r = (1,(Y.leviPart r).2) := finite_leviPart Y k
  rw [← he, unipPart, inv_mul_cancel_right]
  rfl

end Colmez.RankChain
