import ColmezArithmetic.BostRoots
import ColmezArithmetic.SeparationMarks

/-!
# The cyclotomic columns are scaled relative traces on rational vectors
-/

noncomputable section
namespace Colmez

open New NumberField InfinitePlace New.WeilData Finset
open scoped Classical

variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]

theorem TypeExtends.sum_over_place (h : TypeExtends (algebraMap F E))
    (w : InfinitePlace F) (x : E) :
    ∑ u : InfinitePlace E with u.comap (algebraMap F E) = w, Φ u x =
      Φ w (Algebra.trace F E x) := by
  let : Algebra F ℂ := (Φ w).toAlgebra
  have hn : Φ w (Algebra.trace F E x) = ∑ σ : E →ₐ[F] ℂ, σ x := trace_eq_sum_embeddings ℂ
  rw [hn]
  obtain ⟨v, hv⟩ := h.lift_mark w
  have hc (σ : E →ₐ[F] ℂ) : Φ (InfinitePlace.mk σ) = σ.toRingHom := by
    let ρ : MarkFiber F (Φ v) 1 :=
      ⟨σ.toRingHom, (RingHom.ext fun r => σ.commutes r).trans hv.symm, by simp⟩
    exact congrArg Subtype.val ((markEquiv h v 1).apply_symm_apply ρ)
  refine Finset.sum_bij' (fun u hu => ⟨Φ u, fun r => ?_⟩) (fun σ _ => .mk σ) ?_ ?_ ?_
    (fun σ _ => AlgHom.toRingHom_injective (hc σ)) ?_
  · have hw := (Finset.mem_filter.mp hu).2
    exact RingHom.congr_fun ((h.chosen u).trans (congrArg Φ hw)) r
  · simp
  · intro σ _
    have he : σ.toRingHom.comp (algebraMap F E) = Φ w := RingHom.ext fun r => σ.commutes r
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [comap_mk]; exact (congrArg InfinitePlace.mk he).trans (mk_Φ w)⟩
  · intro u _
    exact mk_Φ u
  · intro u _
    rfl


namespace Vacuum

variable [WeilData E] [WeilData F]

theorem column_realImage (h : TypeExtends (algebraMap F E))
    (hj : (WeilData.j : E) = algebraMap F E (WeilData.j : F))
    {q : ℕ} (ζ : E) (j : Fin q × Fin q) (x : Unit → E) :
    sumRow (Prod.map (fun u : InfinitePlace E => u.comap (algebraMap F E)) (id : Unit → Unit))
      (column ζ) j (realImage x) =
    realImage (fun i => Algebra.trace F E (ζ ^ j.1.val * x i) / (q : F)) := by
  funext ⟨w,⟨⟩⟩
  rw [sumRow_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  simp only [Prod.map_apply,id_eq,Prod.mk.injEq,and_true,← sum_filter,
    realImage_apply,map_div₀,map_natCast,← h.sum_over_place,Finset.sum_div]
  refine sum_congr rfl fun u hu => ?_
  have hw := (mem_filter.mp hu).2
  have hj' : Φ u (WeilData.j : E) = Φ w (WeilData.j : F) := by
    rw [hj]
    exact RingHom.congr_fun ((h.chosen u).trans (congrArg Φ hw)) _
  simp only [column,map_mul,val_scaleIdele_fst,hj',div_eq_mul_inv]
  ring

end Vacuum

end Colmez
