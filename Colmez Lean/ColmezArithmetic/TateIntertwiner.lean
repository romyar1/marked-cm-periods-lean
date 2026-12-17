import ColmezArithmetic.TateScaledPeriod
import ColmezArithmetic.TateScalarReduction

/-!
# Rational intertwiners from cleared stage symmetries

Adapted from Axiom Math, c578e9b1, Apache 2.0,
`New/Derivatives/Vacuum/MarkedFrameEndomorphisms.lean`, lines 116–207.
Here the lattice map is a field automorphism followed by multiplication
by an arbitrary nonzero stage scalar. The computation on the rational
ray keeps that scalar until the final division in the stage field.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory Classical
namespace Colmez.Vacuum

variable {E K : Type} [Field E] [CMType E] [W : WeilData E] [Field K]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

variable (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E} [W' : WeilData (WithPlaceEmbedding E pe)]
    (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))

private theorem exists_frame_projection (f : (𝔸f E)ˣ)
    (square : ∀ y : 𝔸f E, specMap σ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (fun _ : Unit ↦ W.α.inv * y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)))).left) :
    ∃ (p : (Over.map (specMap σ.toRingHom)).obj
        ((Over.pullback (complexBase (σ.toRingHom.comp η))).obj M.group) ⟶
        (Over.pullback (complexBase η)).obj M.group)
      (H : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) p),
      ∀ y : 𝔸f E, H.pullSection (C.idealPoint y) = D.idealPoint (f.val * y) := by
  obtain ⟨p,H,_,onPoints⟩ := exists_conjugateFibreProjection (M := M) (η := η) σ
  refine ⟨p,H,fun y ↦ (onPoints _ _).2 ?_⟩
  simp only [GeometricFibreChart.idealPoint, AddEquiv.apply_symm_apply]
  exact square y

set_option maxHeartbeats 1450000 in
theorem intertwines_of_periods (f : (𝔸f E)ˣ)
    (square : ∀ y : 𝔸f E, specMap σ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (fun _ : Unit ↦ W.α.inv * y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)))).left)
    {F : Type} [Field F] [NumberField F] [Algebra F E]
    (source : ∀ g : Gal(E/F), ∃ (a : E) (φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group), a ≠ 0 ∧ IsAdditive φ ∧
      ∀ y : 𝔸f E, C.idealPoint y ≫ φ = C.idealPoint (algebraMap E (𝔸f E) a * adeleMap g.toRingHom y)) :
    TateIntertwines F f := by
  obtain ⟨p,H,read⟩ := exists_frame_projection σ C D f square
  intro g
  obtain ⟨a,φ,ha,hφ,hsource⟩ := source g
  let : IsAdditive φ := hφ
  let : IsLinear (R := ℤ) φ := by
    refine { hφ with smul_id_comp := ?_ }
    intro i
    let Y := (Over.pullback (complexBase η)).obj M.group
    let m : Module ℤ (Y ⟶ Y) := ModuleObj.homModule (O := ℤ) Y
    change (m.smul i (𝟙 Y)) ≫ φ = m.smul i φ
    rw [int_smul_eq_zsmul m, int_smul_eq_zsmul m]
    simpa only [IsAddMonHom.addMonoidHom_apply,Category.id_comp] using
      (IsAddMonHom.addMonoidHom φ Y).map_zsmul i (𝟙 Y)
  obtain ⟨ψ,_,hψ,hsq⟩ := H.exists_hom_baseChange H (𝟙 _) φ
  let : IsLinear (R := ℤ) ψ := hψ
  obtain ⟨c,hc⟩ := D.exists_scalar_on_rational_ray ψ
  let T := adeleMap g.toRingHom
  let A := algebraMap E (𝔸f E)
  have val : f.val * (A a * T f.inv) = A c := by
    apply D.eq_of_idealPoint_division
    intro n hn
    let l := A ((n : E)⁻¹)
    let z := f.inv * l
    have straight : f.val * z = l := by
      rw [show z = f.inv * _ from rfl,← mul_assoc,f.val_inv,one_mul]
    have hg : T l = l := by
      unfold T l A
      rw [adeleMap_algebraMap]
      simp
    have hz : f.val * (A a * T f.inv) * l = f.val * (A a * T z) := by
      rw [mul_assoc,mul_assoc,← hg,← map_mul]
    change D.idealPoint ((f.val * (A a * T f.inv)) * l) = D.idealPoint (A c * l)
    rw [hz,← read,← hsource,← hsq,read,straight]
    exact hc n hn
  have hv : T f.inv * T f.val = 1 := by rw [← map_mul,f.inv_val,map_one]
  have hi : A a⁻¹ * A a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  refine ⟨(show E from c) / a,?_⟩
  change f.val = A ((show E from c) / a) * T f.val
  rw [div_eq_mul_inv,map_mul,← val]
  calc
    _ = f.val * (A a⁻¹ * A a) * (T f.inv * T f.val) := by rw [hi,hv,mul_one,mul_one]
    _ = _ := by ring

theorem conjugate_intertwines
    [ModuleObj (𝓞 E) M.group] (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    {F : Type} [Field F] [NumberField F] [Algebra F E]
    (source : ∀ g : Gal(E/F), ∃ (a : E) (φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group), a ≠ 0 ∧ IsAdditive φ ∧
      ∀ y : 𝔸f E, C.idealPoint y ≫ φ = C.idealPoint (algebraMap E (𝔸f E) a * adeleMap g.toRingHom y)) :
    let f := markedPairFrame pe (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
    TateIntertwines F f := by
  intro f
  refine intertwines_of_periods σ C D f ?_ source
  intro y
  let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
  have eq := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose_spec.1 (fun _ : Unit ↦ W.α.inv * y)
  have hs : (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)) = a.val.val • (fun _ : Unit ↦ W.α.inv * y) := by
    funext i
    change (show 𝔸f E from W'.α.inv) * (((show 𝔸f E from W'.α.val) * a.val.val * W.α.inv) * y) = a.val.val * (W.α.inv * y)
    let β : (𝔸f E)ˣ := W'.α
    change β.inv * ((β.val * a.val.val * W.α.inv) * y) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, β.inv_val, one_mul, mul_assoc]
  rw [hs]
  exact eq

end Colmez.Vacuum
