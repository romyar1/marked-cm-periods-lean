import ColmezArithmetic.GoodPointMap
import ColmezArithmetic.OrdinaryBlocks
import Lib.General.Geometry.LineBundles

/-!
# Reading a regular section on matched formal points
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {X : Scheme.{0}} {u : T → MvPowerSeries I ℂ_[p]}
    (hu : ∀ i, (u i).constantCoeff = 0) (ξ : ℂ →+* ℂ_[p])

def expand : MvPowerSeries T (valRingCp p) →+* MvPowerSeries I ℂ_[p] :=
  (substAlgHom (R := ℂ_[p]) (hasSubst_of_constantCoeff_zero hu)).toRingHom.comp seriesToCp

theorem expand_apply (f : MvPowerSeries T (valRingCp p)) :
    expand hu f = (seriesToCp f).subst u := substAlgHom_apply (hasSubst_of_constantCoeff_zero hu) _

variable (q : Spec (of (MvPowerSeries I ℂ)) ⟶ X)
    (t : Spec (of (MvPowerSeries T (valRingCp p))) ⟶ X)

/-- Equality after extending both coefficient rings to Cₚ and
inserting the formal exponential at the integral point. -/
def Matched : Prop :=
  specMap (MvPowerSeries.map ξ) ≫ q = specMap (expand hu) ≫ t

variable {hu ξ q t}

theorem Matched.read (h : Matched hu ξ q t) {W : X.Opens} {f : PointFn X}
    (hf : f.IsRegularOn W) (hq : LandsIn q W) (ht : LandsIn t W) :
    MvPowerSeries.map ξ (f _ q) = expand hu (f _ t) := by
  calc
    _ = f _ (specMap (MvPowerSeries.map ξ) ≫ q) := (hf (ofHom _) q hq).symm
    _ = f _ (specMap (expand hu) ≫ t) := congrArg (f _) h
    _ = _ := hf (ofHom _) t ht

theorem Matched.section (h : Matched hu ξ q t) {J : Type} {L : LineBundle X J}
    {f : J → PointFn X} (hf : L.IsSection f) {j : J}
    (hq : LandsIn q (L.opens j)) (ht : LandsIn t (L.opens j)) :
    MvPowerSeries.map ξ (f j _ q) ∈ functions u hu :=
  (mem_iff _ _).mpr ⟨f j _ t,(expand_apply _ _).symm.trans (h.read (hf.1 j) hq ht).symm⟩

def normalized (F : MvPowerSeries I ℂ) : MvPowerSeries I ℂ :=
  C (F.constantCoeff)⁻¹ * F

omit [Fintype T] in
theorem normalized_origin {F : MvPowerSeries I ℂ} (hF : IsUnit F) :
    (normalized F).constantCoeff = 1 := by
  rw [normalized,map_mul,constantCoeff_C,inv_mul_cancel₀ (hF.map constantCoeff).ne_zero]

theorem Matched.frame (h : Matched hu ξ q t) {J : Type} {L : LineBundle X J}
    {f : J → PointFn X} (hf : L.IsFrame f) {j : J}
    (hq : LandsIn q (L.opens j)) (ht : LandsIn t (L.opens j)) :
    MvPowerSeries.map ξ (normalized (f j _ q)) ∈ functions u hu := by
  have he := congrArg constantCoeff (h.read (hf.1.1 j) hq ht)
  rw [constantCoeff_map,expand_apply,origin_subst _ hu,seriesToCp,constantCoeff_map] at he
  obtain ⟨d,hd⟩ := ((hf.2 j _ t ht).map constantCoeff).exists_right_inv
  have hd' : (d : ℂ_[p]) = (ξ (constantCoeff (f j _ q)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [he]
    exact congrArg (valRingCp p).subtype hd
  rw [normalized,map_mul,MvPowerSeries.map_C,map_inv₀,← hd']
  refine (functions u hu).mul_mem ((mem_iff _ _).mpr ⟨C d,?_⟩) (h.section hf.1 hq ht)
  rw [seriesToCp,MvPowerSeries.map_C,subst_C]
  rfl

end Colmez.Local.FrameReading
