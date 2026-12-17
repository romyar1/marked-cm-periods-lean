import ColmezArithmetic.GoodRamified
import ColmezArithmetic.GoodCell

/-!
# The entire fixed-prime matrix from a single smooth frame and its translates
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] fixedGeometryPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    (e : I ≃ InfinitePlace s.L) {P : Parameters I T p.val} {U : MvPowerSeries I ℂ_[p.val]}

omit [IsGalois ℚ K] [Fintype m] [Fintype n] in
theorem fixedComparisons_cell (c : m × n)
    (h : s.FixedComparisons M B p ι (fun i => s.bottomBlock (e i)) U) :
    s.FixedComparisons M B p ι (fun j : I × m × n => s.bottomBlock (e j.1)) (injectCell c U) := by
  refine ⟨(cell_origin c U).trans h.normalized,cell_cube c h.normalized h.cube,?_,?_⟩
  · intro i v k hv hk
    rw [cell_rescale,cell_rescale,← cell_pow]
    exact cell_equiv c (h.similitude i v k hv hk)
  · intro i j hij z
    rw [cell_biform c _ _ h.normalized,cell_biform c _ _ h.normalized]
    exact cell_equiv c (h.adjunction i j hij z)

omit [IsGalois ℚ K] in
theorem fixedSections_of_smooth {t : I → ℂ_[p.val]} (ht : ∀ i, Integral (rescale t (P.u i)))
    (h : s.SmoothFrame M B p ι e P U) (hm : s.SmoothSimilitudes M B p ι e P U)
    {G : MvPowerSeries (I × m × n) ℂ_[p.val]} (hg : SmoothMatrix P U G) :
    s.FixedSections M B p ι (fun j : I × m × n => s.bottomBlock (e j.1))
      (rescale (fun j => t j.1) G) := by
  have hu := s.fixedComparisons_of_smooth M B p ι e P U ht h hm
  obtain ⟨k,V,w,hf,hV⟩ := hg.scale ht
  let b := (Fintype.equivFin (m × n)).symm
  refine ⟨k,Fintype.card (m × n),w,fun j i => injectCell (b i) (V j (b i)),?_,?_⟩
  · rw [hf]
    apply sum_congr rfl
    intro j _
    rw [b.prod_comp (fun c => injectCell c (V j c))]
  · intro j i
    obtain ⟨d,g,hd,he⟩ := cell_displacement (b i) (hV j (b i))
    exact ⟨d,_,g,hd,s.fixedComparisons_cell M B p ι e _ hu,he⟩

variable (L : Local.Family I p.val)

omit [IsGalois ℚ K] in
theorem fixedGeometry_of_smooth (h : s.SmoothFrame M B p ι e P U)
    (hm : s.SmoothSimilitudes M B p ι e P U) (hg : ∀ j, SmoothMatrix P U (L.F j))
    (hc : ∀ t : I → ℂ_[p.val], (∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) →
      ∀ i, Integral (rescale t (P.u i))) : s.FixedGeometry M B p ι e L := by
  apply s.fixedGeometry_of_Cartier M B p ι e L
  exact fun t ht j => s.fixedSections_of_smooth M B p ι e (hc t ht) h hm (hg j)
end Colmez.ChosenBottom.Stage
