import ColmezArithmetic.SeparationWeilAddressTest
import ColmezArithmetic.SeparationWeilTrivial

/-!
# The commutator on the original polarizing line suffices

Apply the trace-one identity directly to the metric on the original
line. It gives the metric on the diagonal of the associated biextension,
and the graph trivialization then recovers its signed multiplier.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
namespace AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} {F : AnalyticFrame p L}
    {Λ : Submodule ℤ V} {a : V → V → ℂ}

theorem NormLaw.dual (h : F.NormLaw Λ a) :
    F.inv.NormLaw Λ (fun l z => (a l z)⁻¹) := by
  intro l hl z i hi
  change ‖(F.value (z+l) i)⁻¹‖ = ‖(a l z)⁻¹‖ * ‖(F.value z i)⁻¹‖
  rw [norm_inv,h _ hl _ _ hi,mul_inv,norm_inv,norm_inv]

end AnalyticFrame

namespace Poincare
open IntegralSection Refinement WeilComparison
section
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {J : Type} (M : LineBundle A.left J)
    {O : Type} [Ring O] [ModuleObj O A] (a : O)

theorem diagonal_eq :
    diagonalLine (associated M) a =
      ((M.pull (𝟙 A + a • 𝟙 A).left).mul (M.pull (0 : A ⟶ A).left)).mul
        ((M.mul (M.pull (a • 𝟙 A).left)).inv) := by
  let p := lift (𝟙 A) (a • 𝟙 A)
  let f (z : A ⊗ A ⟶ A) := M.pull (p ≫ z).left
  change ((f (fst A A + snd A A)).mul (f 0)).mul ((f (fst A A)).mul (f (snd A A))).inv = _
  simp only [f,p,comp_add,comp_zero,lift_fst,lift_snd,Over.id_left,LineBundle.pull_id]

end

variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {J : Type} {M : LineBundle B.A.left J}
    (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) M)
    (a : 𝓞 E)

set_option maxHeartbeats 1800000 in
theorem diagonal_metric (act : C.Equivariant)
    (metric : F.Metric (realLattice E Unit) (fockForm _))
    (ha : a + star a = 1) (ht : (a : E) = WeilData.traceOne) :
    ∃ G : AnalyticFrame (fun z => (C.e z).left) (diagonalLine (associated M) a),
      G.Metric (realLattice E Unit) (fockForm _) := by
  rw [diagonal_eq]
  have hF : F.NormLaw (realLattice E Unit) factor := by
    intro l hl z i hi
    rw [metric _ hl _ _ hi,factor,norm_mul,signed_appell.norm_eq_one _ hl,one_mul]
  let f := a • 𝟙 B.A
  let d := diagonal a
  let c := ContinuousLinearMap.id ℂ (TorusSpace E) + d
  have hf (z : TorusSpace E) : (C.e z).left ≫ f.left = (C.e (d z)).left := by
    simp only [f,d,← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,act a]
  have hg (z : TorusSpace E) : (C.e z).left ≫ (𝟙 B.A + f).left = (C.e (c z)).left := by
    change (C.e z).left ≫ (𝟙 B.A + f).left = (C.e (z + diagonal a z)).left
    simp only [f,← Over.comp_left,comp_add,ModuleObj.comp_smul,Category.comp_id,map_add,act a]
  have ho (z : TorusSpace E) : (C.e z).left ≫ (0 : B.A ⟶ B.A).left = (C.e 0).left := by
    simp only [← Over.comp_left,comp_zero,map_zero]
  let Z := F.pull (q := fun z => (C.e z).left) (0 : B.A ⟶ B.A).left 0 ho
  have hz : Z.NormLaw (realLattice E Unit) (fun _ _ => 1) := by
    intro l _ z i _
    rw [norm_one,one_mul]
    rfl
  have hx := hF.pull (𝟙 B.A + f).left c hg (fun l hl => add_mem hl (diagonal_lattice a hl))
  have hy := hF.pull f.left d hf (fun _ hl => diagonal_lattice a hl)
  have hn := (hx.mul hz).mul (hF.mul hy).dual
  refine ⟨((F.pull (𝟙 B.A + f).left c hg).mul Z).mul ((F.mul (F.pull f.left d hf)).inv),?_⟩
  intro l hl z i hi
  have ht' : factor (c l) (c z) = factor l z * factor l z * factor (d l) (d z) :=
    factor_trace a ha ht hl z
  have he : factor (c l) (c z) * 1 * (factor l z * factor (d l) (d z))⁻¹ = factor l z := by
    rw [ht',mul_one,mul_assoc (factor l z) (factor l z),mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero (Refinement.factor_ne hl z)
        (Refinement.factor_ne (diagonal_lattice a hl) _)),mul_one]
  have hv := hn l hl z i hi
  dsimp only at hv
  rw [he,factor,norm_mul,signed_appell.norm_eq_one _ hl,one_mul] at hv
  exact hv

set_option maxHeartbeats 2450000 in
theorem pairing_diagonal (hc : C.Covers) (act : C.Equivariant)
    (hp : PolarizedClass B σ E M.picClass) (test : FinitePairing (B := B) M C.e) :
    FinitePairing (B := B) (diagonalLine (associated M) (characteristic E)) C.e := by
  have par := Change.symmetric_of_fibre (complexMap σ) (complexMap_injective σ)
    (A := B.A) (c := M.picClass) hp.1
  have pol := associated_polarization C M hc hp
  obtain ⟨A,hA⟩ := C.metric_of_pairing_along hc act par test
  obtain ⟨G,hG⟩ := diagonal_metric C A (characteristic E) act hA (characteristic_trace E) rfl
  have aut := C.signed_of_metric_along G (characteristic E) hc act hG (characteristic_trace E)
    rfl (pol.graph (characteristic E) (characteristic_trace E))
  exact C.pairing_of_signed_along G hc act (pol.parallelogram _) aut

variable {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {k : J}
local notation "f" => axisMap B U e i hs

set_option maxHeartbeats 2300000 in
theorem finite_of_original
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)
    (hp : PolarizedClass B σ E M.picClass)
    (hi : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k))
    (ht : ∀ (N : ℕ) (hN : N ≠ 0), N • generatorImage f hN = 0)
    (test : FinitePairing (B := B) M f) : FiniteMarking U e i hs M k := by
  refine ⟨hp,hi,ht,?_⟩
  let _ := U.lattice
  have act (a : 𝓞 E) (w : TorusSpace E) : f (diagonal a w) = a • f w := by
    change U.u (Axis.linear e i (B.regular σ) hs (diagonal a w)) =
      a • U.u (Axis.linear e i (B.regular σ) hs w)
    rw [Axis.linear_action e i (B.regular σ) hs d σ ha,U.action]
  have per := (test.tests act ht).ker (Axis.linear e i (B.regular σ) hs) (fun w => U.ker _)
  let G := SectionLine.trivial U
  let X := bareChart U e i hs G per
  exact pairing_diagonal X (bare_covers U e i hs G per)
    (bare_equivariant U e i hs G per ha) hp test

end Poincare
end Colmez.Vacuum
