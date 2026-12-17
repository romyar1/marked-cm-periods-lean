import ColmezArithmetic.BostTrace
import ColmezArithmetic.BostTransfer

/-!
# Integral period control for the relative trace frame
-/

noncomputable section
namespace Colmez.Vacuum

open New New.stdLattice NumberField
open scoped Classical

variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
  [WE : WeilData E] [WF : WeilData F] {q d : ℕ} {ζ : E}

omit [Algebra F E] in
theorem cleared_lattice (hd : (d : 𝔸f E) * WE.α.val ∈ Ô E) {x : Unit → E}
    (hx : x ∈ idealLattice E Unit) (i : Unit) : IsIntegral ℤ ((d : E) * x i) := by
  apply algebraMap_mem_Ô.mp
  have he : algebraMap E (𝔸f E) ((d : E) * x i) =
      (d * WE.α.val) * finiteImage x i := by
    change algebraMap E (𝔸f E) _ = _ * (WE.α⁻¹.val * algebraMap E (𝔸f E) (x i))
    rw [map_mul,map_natCast]
    linear_combination -(d : 𝔸f E) * algebraMap E (𝔸f E) (x i) * WE.α.val_inv
  rw [he]
  exact mul_mem hd ((mem_idealLattice.mp hx) i)

theorem trace_periods (hq : q ≠ 0) (hz : IsPrimitiveRoot ζ q)
    (hd : (d : 𝔸f E) * WE.α.val ∈ Ô E) (hi : WF.α⁻¹.val ∈ Ô F)
    (j : Fin q × Fin q) (x : Unit → E) (hx : x ∈ idealLattice E Unit) :
    (fun i => Algebra.trace F E (ζ ^ j.1.val * ((((q*d : ℕ) : E) • x) i)) / (q : F)) ∈
      idealLattice F Unit := by
  apply mem_idealLattice.mpr
  intro i
  apply mul_mem hi
  apply algebraMap_mem_Ô.mpr
  have ht : ζ ^ j.1.val * ((((q*d : ℕ) : E) • x) i) =
      q • (ζ ^ j.1.val * ((d : E) * x i)) := by
    rw [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
    ring
  dsimp only
  rw [ht,map_nsmul,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq)]
  exact Algebra.isIntegral_trace (((hz.isIntegral (Nat.pos_of_ne_zero hq)).pow _).mul
    (cleared_lattice hd hx i))

def pullColumns (h : TypeExtends (algebraMap F E))
    (hj : (WeilData.j : E) = algebraMap F E (WeilData.j : F))
    (hq : q ≠ 0) (hz : IsPrimitiveRoot ζ q)
    (he : ∀ u v : InfinitePlace E, u.comap (algebraMap F E) = v.comap (algebraMap F E) →
      Φ u ζ = Φ v ζ → u = v)
    (hd : (d : 𝔸f E) * WE.α.val ∈ Ô E) (hi : WF.α⁻¹.val ∈ Ô F) :
    PullSystem E F (Fin q × Fin q) (q*d) where
  L := sumRow (Prod.map (fun u : InfinitePlace E => u.comap (algebraMap F E))
    (id : Unit → Unit)) (column ζ)
  form := sumRow_form _ _ (column_tight hq hz _ he)
  rational j x := ⟨_,column_realImage h hj ζ j x⟩
  periods j x hx := ⟨_,trace_periods hq hz hd hi j x hx,column_realImage h hj ζ j _⟩

end Colmez.Vacuum
