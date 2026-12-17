import ColmezArithmetic.SeparationSeedUniform
import ColmezArithmetic.SeparationSeedSigned
import ColmezArithmetic.SeparationSeedPull
import ColmezArithmetic.SeparationSeedRead

/-!
# Constructing the doubled theta coordinates

Apply the automorphy law recovered from the signed section to the
normalized analytic frame. Pull it along doubling, then change to
any generated presentation of the pullback line.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension.Uniform
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} {R : M.Extension} {e : R.k →+* ℂ} {K : H.Chart τ F}
    {j : H.I} (T : R.Uniform e K)

set_option maxHeartbeats 1600000 in
theorem theta [ModuleObj (𝓞 F) R.A] (ha : T.Action) (hg : R.Generated e)
    (D : K.Local j) (hs : K.Signed) :
    ∃ P : R.Theta e K j, P.Action := by
  obtain ⟨χ,hχ,hw⟩ := K.signed_type hs
  obtain ⟨I,N,hn,he⟩ := hg
  have hc : N.picClass = (H.bundle.pull (R.project e)).picClass := by
    exact he
  obtain ⟨u,hu⟩ := LineBundle.picClass_eq_iff.mp hc
  let G := D.F.pull (R.project e) (multiplication F 1) T.doubled
  have h₁ := D.F.pull_multiplier (R.project e) (multiplication F 1) T.doubled
    T.stable (D.multiplier hs T.holomorphic hw)
  have h₂ := AnalyticFrame.pull_appell (multiplication F 1) T.stable hχ
  obtain ⟨θ,⟨hθ⟩,hval⟩ := G.coordinates T.U.holomorphicAt hn hu h₂ T.U.atGeneric_add_of_mem h₁
  have val (z : TorusSpace F) i k (hi : θ z i ≠ 0)
      (hk : LandsIn (K.e (multiplication F 1 z)).left (H.bundle.opens k)) :
      θ z i * u (i,k) (of ℂ) (atGeneric T.U.expMap z) = D.F.value (multiplication F 1 z) k :=
    hval z i k (((hθ.hasFieldCoords z) i).1.mpr (isUnit_iff_ne_zero.mpr hi))
      (landsIn_preimage.mpr (by rw [T.doubled]; exact hk))
  obtain ⟨i,hi⟩ := (hθ.hasFieldCoords 0).exists_ne_zero
  have hframe : (N.mul (R.line.pull (R.π e).left).inv).IsFrame u := by
    rw [line,← LineBundle.pull_comp]
    exact hu
  refine ⟨⟨T.U,T.uniform,I,N,_,θ,hθ,u,hframe,i,hi,D.inside,?_,?_⟩,ha⟩
  · rw [val 0 i j hi (by rw [map_zero]; exact D.inside),map_zero,D.rigid]
  · intro z
    obtain ⟨a,ha⟩ := (hθ.hasFieldCoords z).exists_ne_zero
    exact ⟨a,ha,(val z _ _ ha (K.inside _)).trans (D.frame _)⟩

end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension.Uniform
