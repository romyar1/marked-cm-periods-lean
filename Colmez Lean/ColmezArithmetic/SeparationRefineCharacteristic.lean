import ColmezArithmetic.SeparationRefineDouble
import ColmezArithmetic.SeparationRefineVisible
import ColmezArithmetic.SeparationRefineMultiplier
import ColmezArithmetic.SeparationRefineProduct

/-!
# The unsquared comparison on the actual marked line

On the signed uniformization the quotient of the two line expressions
has trivial automorphy factor. Its pullback by doubling is algebraically
trivial by Rosati symmetry. The periodic-frame descent therefore gives
the unsquared algebraic identity, including the constant at zero.
-/
noncomputable section
open New New.Variety New.Arakelov New.WeilData NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} [ModuleObj (𝓞 E) B.A] {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (a : 𝓞 E)

set_option maxHeartbeats 1250000 in
theorem ratio_frame (act : C.Equivariant)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (ha : a + star a = 1) (ht : (a : E) = traceOne) :
    ∃ G : AnalyticFrame (fun z => (C.e z).left) (ratio H.bundle a),
      G.Transforms (realLattice E Unit) (fun _ _ => 1) ∧
        ∀ (z : TorusSpace E) (i : H.I),
          G.value z ((i,(i,i)),((i,i),i)) = F.value (z + diagonal a z) i *
            (F.value 0 i * F.value 0 i) * (F.value z i * F.value z i * F.value (diagonal a z) i)⁻¹ := by
  let f := a • 𝟙 B.A
  refine F.quotient_frame (a := factor) f.left (diagonal a) (𝟙 B.A + f).left
    (0 : B.A ⟶ B.A).left ?_ ?_ ?_ (fun _ hl => diagonal_lattice a hl)
    aut (fun _ hl z => factor_trace a ha ht hl z) (fun _ hl z => factor_ne hl z)
  · intro z
    simp only [f,← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,act a]
  · intro z
    simp only [f,← Over.comp_left,comp_add,ModuleObj.comp_smul,Category.comp_id,map_add,act a]
  · intro z
    simp only [← Over.comp_left,comp_zero,map_zero]

set_option maxHeartbeats 1550000 in
theorem ratio_trivial (hc : C.Covers) (act : C.Equivariant)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hp : H.bundle.picClass.ParallelogramLaw) (hr : H.Adjoint E)
    (ha : a + star a = 1) (ht : (a : E) = traceOne) :
    (ratio H.bundle a).picClass = 0 := by
  obtain ⟨G,hG,_⟩ := C.ratio_frame F a act aut ha ht
  refine C.zero_of_periodic _ hc G ?_ (ratio_origin _ _)
    (ratio_double a (star a) H.bundle hp ha (hr a _ _))
  intro z w i he hi
  have hl : w - z ∈ realLattice E Unit := by rw [← C.kernel,map_sub,he,sub_self]
  have ht := hG _ hl z i hi
  rw [show z+(w-z) = w by abel,one_mul] at ht
  exact ht.symm

end Colmez.Vacuum.IntegralSection.Chart
