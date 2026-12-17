import ColmezArithmetic.SeparationWeilExistence

/-!
# The rank of the pushforward after principalization

Assume that the pushforward has been made free. Algebraizing the
marked vacuum gives positive rank, and comparison of the complex
readings of any two sections bounds the rank by one.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement SectionLine

private theorem singleton_basis {R : Type} [CommRing R] [Nontrivial R]
    {X : Type*} [AddCommGroup X] [Module R X] [Module.Free R X]
    (hn : ∃ x : X, x ≠ 0)
    (rel : ∀ x y : X, x ≠ 0 → ∃ d a : R, d ≠ 0 ∧ d • y = a • x) :
    Nonempty (Module.Basis Unit R X) := by
  obtain ⟨x,hx⟩ := hn
  let _ : Nontrivial X := ⟨x,0,hx⟩
  let b := Module.Free.chooseBasis R X
  let I := Module.Free.ChooseBasisIndex R X
  have h (i j : I) : i = j := by
    by_contra hij
    obtain ⟨d,a,hd,he⟩ := rel (b i) (b j) (b.ne_zero _)
    apply hd
    simpa [hij] using congrArg (fun v => b.repr v j) he
  let e : I ≃ Unit := ⟨fun _ => (),fun _ => b.index_nonempty.some,fun _ => h _ _,fun _ => rfl⟩
  exact ⟨b.reindex e⟩

variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    {I : Type} {M : LineBundle B.A.left I} (C : H.Chart σ E)
    {J : Type} [Finite J] {T : LineBundle (fibre σ B.A).left J}
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))

include hc aut in
set_option maxHeartbeats 1100000 in
theorem proportional_along (s t : M.H0 (𝓞 L)) (hs : s ≠ 0) :
    ∃ r : L, SectionLine.Proportional σ s t (σ r) := by
  obtain ⟨c,hc'⟩ := C.scalar_along F hc.1 aut s
  have hn : c ≠ 0 := by
    obtain ⟨p,i,hi,hne⟩ := SectionLine.nonzero σ s hs
    obtain ⟨z,rfl⟩ := C.onto p
    intro h
    exact mul_ne_zero (F.nonzero _ _ hi) hne ((hc' z i hi).trans (by rw [h,zero_mul]))
  obtain ⟨d,hd⟩ := C.scalar_along F hc.1 aut t
  have h : SectionLine.Proportional σ s t (d/c) := by
    intro p i hi
    obtain ⟨z,rfl⟩ := C.onto p
    apply mul_left_cancel₀ (F.nonzero _ _ hi)
    rw [hd _ _ hi,mul_left_comm (F.value z i),hc' _ _ hi,← mul_assoc,div_mul_cancel₀ _ hn]
  obtain ⟨r,hr⟩ := h.descend hs
  exact ⟨r,hr.symm ▸ h⟩

include hc aut in
set_option maxHeartbeats 1400000 in
theorem free_basis [Module.Free (𝓞 L) (M.H0 (𝓞 L))]
    (par : M.picClass.ParallelogramLaw)
    (emb : T.IsProjEmbedding (fibre σ B.A).hom) (aux : T.picClass.ParallelogramLaw) :
    Nonempty (Module.Basis Unit (𝓞 L) (M.H0 (𝓞 L))) := by
  apply singleton_basis (C.integral_section F hc aut par emb aux)
  intro s t hs
  obtain ⟨_,hr⟩ := C.proportional_along F hc aut s t hs
  exact hr.clear hs

end Colmez.Vacuum.IntegralSection.Chart
