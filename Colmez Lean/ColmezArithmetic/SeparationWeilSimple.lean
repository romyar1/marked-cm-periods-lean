import ColmezArithmetic.SeparationWeilTrivial
import ColmezArithmetic.SeparationWeilAlongSign

/-!
# The direct image of the marked theta line has rank one

The analytic vacuum theorem makes all complex section readings
proportional. Descent and the fibre test identify the integral lattice
with the span of the chosen section.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open New.ThetaTori New.WeilData Filter Topology
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum.IntegralSection.Chart
open SectionLine
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {H : IntegralSection A}
    {σ : L →+* ℂ} {J : Type} {M : LineBundle A.left J} (C : H.Chart σ E)
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (hol : ∀ z, HolomorphicAt (fun w => (C.e w).left) z)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))

omit [NumberField L] in
include hol aut in
set_option maxHeartbeats 1100000 in
theorem scalar_along (t : M.H0 (𝓞 L)) :
    ∃ c : ℂ, ∀ z i, LandsIn (C.e z).left (M.opens i) →
      F.value z i * t.val i (of ℂ) (C.e z).left = c * entireTheta (stdSpace E Unit).vacElem z := by
  choose j hj using fun z => M.exists_landsIn (C.e z).left
  let f (z : TorusSpace E) := F.value z (j z) * t.val (j z) (of ℂ) (C.e z).left
  have he (z : TorusSpace E) (i : J) (hi : LandsIn (C.e z).left (M.opens i)) :
      f z = F.value z i * t.val i (of ℂ) (C.e z).left := by
    unfold f
    rw [t.property.1.2 (j z) i _ _ (hj z) hi,← mul_assoc,F.transition _ _ _ (hj z) hi]
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  have ht : IsThetaFunction (idealLattice E Unit) f := by
    refine (mem_thetaSpace_iff_isThetaFunction hb).mp ⟨fun z => ?_,?_⟩
    · obtain ⟨h₀,h₁⟩ := hol z (t.property.1.1 (j z)) (hj z)
      apply ((F.analytic z (j z) (hj z)).mul h₁).differentiableAt.congr_of_eventuallyEq
      filter_upwards [h₀] with w hw
      exact he w _ hw
    · intro l hl z
      have hp : C.e (z + l) = C.e z := by rw [map_add,(C.kernel _).mpr hl,add_zero]
      rw [he (z+l) (j z) (by rw [hp]; exact hj z),hp,aut _ hl z _ (hj z),mul_assoc]
      rfl
  obtain ⟨c,hc⟩ := (stdSpace E Unit).isThetaFunction_iff.mp ht
  exact ⟨c,fun z i hi => (he z i hi).symm.trans (congrFun hc z).symm⟩

include hol aut in
set_option maxHeartbeats 1100000 in
theorem basis_along {s : M.H0 (𝓞 L)} (hs : Primitive s) :
    ∃ b : Module.Basis Unit (𝓞 L) (M.H0 (𝓞 L)), b () = s := by
  obtain ⟨c,hc⟩ := C.scalar_along F hol aut s
  have hn : c ≠ 0 := by
    obtain ⟨p,i,hi,hne⟩ := SectionLine.nonzero σ s hs.ne_zero
    obtain ⟨z,rfl⟩ := C.onto p
    intro h
    exact mul_ne_zero (F.nonzero _ _ hi) hne ((hc z i hi).trans (by rw [h,zero_mul]))
  apply hs.basis (σ := σ)
  intro t
  obtain ⟨d,hd⟩ := C.scalar_along F hol aut t
  refine ⟨d / c,fun p i hi => ?_⟩
  obtain ⟨z,rfl⟩ := C.onto p
  apply mul_left_cancel₀ (F.nonzero _ _ hi)
  rw [hd _ _ hi,mul_left_comm (F.value z i),hc _ _ hi,← mul_assoc,div_mul_cancel₀ _ hn]

end Colmez.Vacuum.IntegralSection.Chart
